/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0017

@[expose] public section
set_option linter.all false

-- Module 38/1686: Mathproof.Meta.Problem18ProbabilityAssembly20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Finite probability assembly for Problem 1.8

These lemmas isolate two assembly steps used by the written proof:
second-moment transfer from a uniform reference law, and cancellation between
the number of spectral subspaces and each conditioned block probability.
-/

namespace Mathproof.Problem18ProbabilityAssembly20260930

open scoped BigOperators

theorem sqrt_transfer_core
    (N C e s : ℝ) (hN : 0 < N) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hs : 0 ≤ s) (h2 : s ^ 2 ≤ C * e * N) :
    s / N ≤ Real.sqrt (C * (e / N)) := by
  have hCN : 0 ≤ C * (e / N) := by positivity
  apply (Real.le_sqrt (by positivity) hCN).2
  calc
    (s / N) ^ 2 = s ^ 2 / (N ^ 2) := by ring
    _ ≤ (C * e * N) / (N ^ 2) := by
      exact div_le_div_of_nonneg_right h2 (sq_nonneg N)
    _ = C * (e / N) := by field_simp

/-- A density with bounded uniform second moment transfers a uniform event
bound with the square-root loss used in Section 8.5. -/
theorem weighted_event_probability_le_sqrt
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (ρ : Ω → ℝ) (E : Finset Ω) (C : ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (hC : 0 ≤ C)
    (hsecond : ∑ x, (ρ x) ^ 2 ≤ C * Fintype.card Ω) :
    (∑ x ∈ E, ρ x) / Fintype.card Ω ≤
      Real.sqrt (C * ((E.card : ℝ) / Fintype.card Ω)) := by
  have hsub :
      ∑ x ∈ E, (ρ x) ^ 2 ≤ ∑ x, (ρ x) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
    intro x hx hnx
    positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) ρ
  have hsq :
      (∑ x ∈ E, ρ x) ^ 2 ≤
        C * (E.card : ℝ) * Fintype.card Ω := by
    calc
      (∑ x ∈ E, ρ x) ^ 2 ≤
          (E.card : ℝ) * ∑ x ∈ E, (ρ x) ^ 2 := by
        simpa using hcs
      _ ≤ (E.card : ℝ) * (C * Fintype.card Ω) := by
        exact mul_le_mul_of_nonneg_left (hsub.trans hsecond) (by positivity)
      _ = C * (E.card : ℝ) * Fintype.card Ω := by ring
  apply sqrt_transfer_core (Fintype.card Ω) C E.card
    (∑ x ∈ E, ρ x)
  · positivity
  · exact hC
  · positivity
  · exact Finset.sum_nonneg fun x hx => hρ x
  · exact hsq

/-- The probability of a finite union is at most the sum of its component
probabilities, stated directly for uniform finite sample spaces. -/
theorem family_union_probability_le
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]
    [DecidableEq Ω] [DecidableEq I]
    (E : I → Finset Ω) :
    (((Finset.univ : Finset I).biUnion E).card : ℝ) /
        Fintype.card Ω ≤
      ∑ i : I, ((E i).card : ℝ) / Fintype.card Ω := by
  have hcard :
      ((((Finset.univ : Finset I).biUnion E).card : ℕ) : ℝ) ≤
        ((∑ i : I, (E i).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le :
      ((Finset.univ : Finset I).biUnion E).card ≤
        ∑ i ∈ (Finset.univ : Finset I), (E i).card)
  calc
    _ ≤ ((∑ i : I, (E i).card : ℕ) : ℝ) / Fintype.card Ω :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ i : I, ((E i).card : ℝ) / Fintype.card Ω := by
      rw [Nat.cast_sum, Finset.sum_div]

end Mathproof.Problem18ProbabilityAssembly20260930
end

-- Module 39/1686: Mathproof.Meta.Problem18FourierCore20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact declaration-body lifts from the historical tensor Fourier development
and Hermitian second-moment module. Only imports, namespace, and the ambient
classical scope change.
These are reused results, not additional discoveries. -/
namespace Mathproof.Problem18FourierCore20260930
open scoped BigOperators Matrix
open Matrix Finset Classical
variable {K : Type*} [Field K]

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

theorem trace_matrix_character_radical
    {F i j : Type*} [Field F] [Fintype i] [Fintype j]
    [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (A : Matrix i j K) (y : j → K) :
    (∀ x : i → K, ψ (Algebra.trace F K (∑ k, x k * (A.mulVec y) k)) = 1) ↔
      A.mulVec y = 0 :=
  trace_vector_character_nondegenerate ψ hψ (A.mulVec y)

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

def gramHermitian
    {i j : Type*} [Fintype j] [StarRing K] (N : Matrix i j K) :
    selfAdjoint (Matrix i i K) :=
  ⟨N * Nᴴ, by
    change (N * Nᴴ)ᴴ = N * Nᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩

def rankOneHermitian
    {i : Type*} [StarRing K] (x : i → K) :
    selfAdjoint (Matrix i i K) :=
  ⟨fun a b => x a * star (x b), Matrix.IsHermitian.ext (by
    intro a b
    simp [star_mul])⟩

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

theorem uniform_image_event_mass
    {V G : Type*} [Fintype V] [Fintype G] (P : V → G) (A : Finset G) :
    (∑ y ∈ A, uniformImageWeight P y) =
      ((Finset.univ.filter (fun x => P x ∈ A)).card : ℂ) / Fintype.card V := by
  have h := uniform_image_average P (fun y => if y ∈ A then 1 else 0)
  simpa [mul_ite, Finset.sum_ite] using h

theorem uniform_image_density_second_moment
    {V G : Type*} [Fintype V] [Nonempty V] [AddCommGroup G] [Fintype G]
    (P : V → G) :
    (Fintype.card G : ℝ) * ∑ y, ‖uniformImageWeight P y‖ ^ 2 =
      ∑ χ : AddChar G ℂ,
        ‖(∑ x, χ (P x)) / (Fintype.card V : ℂ)‖ ^ 2 := by
  simpa only [uniform_image_average] using
    (finite_fourier_parseval (uniformImageWeight P)).symm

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

end Mathproof.Problem18FourierCore20260930
end

-- Module 40/1686: Mathproof.Meta.Problem18QuadraticPhase20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact Fourier support and moments of quadratic phases, including characteristic two.
No hypothesis requires the quadratic form to vanish on its polar radical. -/
namespace Mathproof.Problem18QuadraticPhase20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18FourierCore20260930

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem character_sum (χ : AddChar G ℂ) :
    (∑ x, χ x) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases h : χ = 1
  · simp [h]
  · rw [AddChar.sum_eq_zero_of_ne_one h, if_neg h]

theorem phase_polarization (f : G → ℂ) (β : G → AddChar G ℂ)
    (hf : ∀ x, ‖f x‖ = 1)
    (hpol : ∀ x h, f (x+h) = f x * f h * β h x) :
    (∑ x, f x) * (∑ x, star (f x)) = ∑ h, f h * ∑ x, β h x := by
  have he (x : G) : ∑ h, f (x+h) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have hu (x : G) : f x * star (f x) = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hf] using Complex.mul_conj (f x)
  calc
    _ = ∑ x, (∑ h, f (x+h)) * star (f x) := by
      simp_rw [he]; rw [Finset.mul_sum]
    _ = ∑ h, ∑ x, f (x+h) * star (f x) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hpol]
      calc
        _ = (f x * star (f x)) * (f h * β h x) := by ring
        _ = _ := by rw [hu, one_mul]

noncomputable def radicalPhase (f : G → ℂ) (β : G → AddChar G ℂ)
    (R : AddSubgroup G) (h0 : f 0 = 1)
    (hpol : ∀ x h, f (x+h) = f x * f h * β h x)
    (hR : ∀ h, h ∈ R ↔ β h = 1) : AddChar R ℂ where
  toFun x := f x
  map_zero_eq_one' := h0
  map_add_eq_mul' x y := by
    change f (x.val+y.val) = f x.val * f y.val
    rw [hpol, (hR y).mp y.property]
    simp

theorem phase_norm_sq (f : G → ℂ) (β : G → AddChar G ℂ)
    (R : AddSubgroup G) (h0 : f 0 = 1) (hf : ∀ x, ‖f x‖ = 1)
    (hpol : ∀ x h, f (x+h) = f x * f h * β h x)
    (hR : ∀ h, h ∈ R ↔ β h = 1) :
    ‖∑ x, f x‖ ^ 2 =
      if radicalPhase f β R h0 hpol hR = 1 then
        (Fintype.card G : ℝ) * Fintype.card R else 0 := by
  have he := phase_polarization f β hf hpol
  have hi (h : G) : ∑ x, β h x =
      if h ∈ R then (Fintype.card G : ℂ) else 0 := by
    simp only [character_sum, ← hR]
  simp_rw [hi, mul_ite, mul_zero] at he
  have hs : (∑ h : G, if h ∈ R then f h * (Fintype.card G : ℂ) else 0) =
      (Fintype.card G : ℂ) * ∑ h : R, radicalPhase f β R h0 hpol hR h := by
    rw [← Finset.sum_filter]
    have hs1 : (∑ a ∈ Finset.univ.filter (fun a : G => a ∈ R),
        f a * (Fintype.card G : ℂ)) =
        ∑ a : R, f a.val * (Fintype.card G : ℂ) :=
      Finset.sum_subtype _ (by intro x; simp) _
    rw [hs1, ← Finset.sum_mul]
    change (∑ a : R, f a.val) * _ = _ * (∑ a : R, f a.val)
    exact mul_comm _ _
  rw [hs, character_sum] at he
  have hc : ∑ x, star (f x) = star (∑ x, f x) := by
    exact (map_sum (starRingEnd ℂ) f Finset.univ).symm
  rw [hc] at he
  change (∑ x, f x) * (starRingEnd ℂ) (∑ x, f x) = _ at he
  rw [Complex.mul_conj] at he
  split_ifs at he ⊢ with h
  · have hr := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hr
    simpa only [Complex.normSq_eq_norm_sq] using hr
  · have hr := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hr
    simpa only [Complex.normSq_eq_norm_sq] using hr

theorem phase_mean_dichotomy (f : G → ℂ) (β : G → AddChar G ℂ)
    (R : AddSubgroup G) (h0 : f 0 = 1) (hf : ∀ x, ‖f x‖ = 1)
    (hpol : ∀ x h, f (x+h) = f x * f h * β h x)
    (hR : ∀ h, h ∈ R ↔ β h = 1) :
    ‖(∑ x, f x) / (Fintype.card G : ℂ)‖ ^ 2 = 0 ∨
    ‖(∑ x, f x) / (Fintype.card G : ℂ)‖ ^ 2 =
      (Fintype.card R : ℝ) / Fintype.card G := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [norm_div, div_pow, Complex.norm_natCast,
    phase_norm_sq f β R h0 hf hpol hR]
  by_cases h : radicalPhase f β R h0 hpol hR = 1
  · rw [if_pos h]
    right
    field_simp
  · rw [if_neg h]
    exact Or.inl (zero_div _)

theorem phase_parseval (f : G → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (∑ χ : AddChar G ℂ,
      ‖(∑ x, f x * χ x) / (Fintype.card G : ℂ)‖ ^ 2) = 1 := by
  simp_rw [norm_div, div_pow, Complex.norm_natCast]
  rw [← Finset.sum_div, finite_fourier_parseval]
  simp only [hf, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem two_value_power (a c : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (h : a = 0 ∨ a = c) : a^m = a*c^(m-1) := by
  rcases h with h | h
  · rw [h, zero_pow (by omega), zero_mul]
  · rw [h, ← pow_succ', Nat.sub_add_cancel hm]

/-- All positive moments of the Fourier spectrum of a quadratic phase.
This includes phases whose restriction to the polar radical is nontrivial. -/
theorem phase_twist_moment (f : G → ℂ) (β : G → AddChar G ℂ)
    (R : AddSubgroup G) (h0 : f 0 = 1) (hf : ∀ x, ‖f x‖ = 1)
    (hpol : ∀ x h, f (x+h) = f x * f h * β h x)
    (hR : ∀ h, h ∈ R ↔ β h = 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ χ : AddChar G ℂ,
      (‖(∑ x, f x * χ x) / (Fintype.card G : ℂ)‖ ^ 2)^m) =
      ((Fintype.card R : ℝ) / Fintype.card G)^(m-1) := by
  have hd (χ : AddChar G ℂ) := phase_mean_dichotomy (fun x => f x * χ x) β R
    (by simp [h0]) (fun x => by simp [norm_mul, hf, χ.norm_apply])
    (fun x h => by simp only [hpol, AddChar.map_add_eq_mul]; ring) hR
  calc
    _ = ∑ χ : AddChar G ℂ,
        (‖(∑ x, f x * χ x) / (Fintype.card G : ℂ)‖ ^ 2) *
          ((Fintype.card R : ℝ) / Fintype.card G)^(m-1) := by
      apply Finset.sum_congr rfl
      intro χ _
      exact two_value_power _ _ m hm (hd χ)
    _ = _ := by rw [← Finset.sum_mul, phase_parseval f hf, one_mul]

section Quadratic
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Fintype V] [Module K V]

noncomputable def polarCharacter (Q : QuadraticForm K V) (ψ : AddChar K ℂ)
    (h : V) : AddChar V ℂ :=
  ψ.compAddMonoidHom (Q.polarBilin h).toAddMonoidHom

theorem polarCharacter_eq_one_iff (Q : QuadraticForm K V) (ψ : AddChar K ℂ)
    (hψ : ψ ≠ 1) (h : V) :
    polarCharacter Q ψ h = 1 ↔ h ∈ LinearMap.ker Q.polarBilin := by
  change _ ↔ Q.polarBilin h = 0
  rw [← character_detects_linear_map ψ hψ]
  constructor
  · intro he x
    exact congrArg (fun χ : AddChar V ℂ => χ x) he
  · intro he
    ext x
    exact he x

theorem quadratic_phase_polarization (Q : QuadraticForm K V) (ψ : AddChar K ℂ)
    (x h : V) :
    ψ (Q (x+h)) = ψ (Q x) * ψ (Q h) * polarCharacter Q ψ h x := by
  have hp : Q (x+h) = Q x + Q h + Q.polarBilin h x := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    rw [add_comm h x]
    abel
  change ψ (Q (x+h)) = ψ (Q x) * ψ (Q h) * ψ (Q.polarBilin h x)
  rw [hp, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]

/-- Exact Fourier square: zero, or the reciprocal of q raised to polar rank. -/
theorem quadratic_twist_dichotomy (Q : QuadraticForm K V) (ψ : AddChar K ℂ)
    (hψ : ψ ≠ 1) (χ : AddChar V ℂ) :
    ‖(∑ x : V, ψ (Q x) * χ x) / (Fintype.card V : ℂ)‖ ^ 2 = 0 ∨
    ‖(∑ x : V, ψ (Q x) * χ x) / (Fintype.card V : ℂ)‖ ^ 2 =
      ((Fintype.card K : ℝ) ^ Module.finrank K (LinearMap.range Q.polarBilin))⁻¹ := by
  have hd := phase_mean_dichotomy (fun x => ψ (Q x) * χ x) (polarCharacter Q ψ)
    (LinearMap.ker Q.polarBilin).toAddSubgroup
    (by simp) (fun x => by simp [norm_mul, ψ.norm_apply, χ.norm_apply])
    (fun x h => by simp only [quadratic_phase_polarization, AddChar.map_add_eq_mul]; ring)
    (fun h => (polarCharacter_eq_one_iff Q ψ hψ h).symm)
  have hc : Fintype.card (LinearMap.ker Q.polarBilin).toAddSubgroup =
      Fintype.card (LinearMap.ker Q.polarBilin) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hc, linear_kernel_fraction (F := K) Q.polarBilin] at hd
  exact hd

/-- The exact all-character moment identity, valid in characteristic two and
for singular forms. This is the frozen root of this Fourier component. -/
theorem quadratic_twist_moment (Q : QuadraticForm K V) (ψ : AddChar K ℂ)
    (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ χ : AddChar V ℂ,
      (‖(∑ x : V, ψ (Q x) * χ x) / (Fintype.card V : ℂ)‖ ^ 2)^m) =
      (((Fintype.card K : ℝ) ^ Module.finrank K (LinearMap.range Q.polarBilin))⁻¹)^(m-1) := by
  have ht := phase_twist_moment (fun x => ψ (Q x)) (polarCharacter Q ψ)
    (LinearMap.ker Q.polarBilin).toAddSubgroup
    (by simp) (fun x => ψ.norm_apply (Q x))
    (quadratic_phase_polarization Q ψ)
    (fun h => (polarCharacter_eq_one_iff Q ψ hψ h).symm) m hm
  have hc : Fintype.card (LinearMap.ker Q.polarBilin).toAddSubgroup =
      Fintype.card (LinearMap.ker Q.polarBilin) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hc, linear_kernel_fraction (F := K) Q.polarBilin] at ht
  exact ht

end Quadratic
end Mathproof.Problem18QuadraticPhase20260930
end

-- Module 41/1686: Mathproof.Meta.Problem18RestrictedPhase20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact Fourier moments on a subspace while summing ambient characters.
This supplies the codimension factor in the conditioned characteristic-two argument. -/
namespace Mathproof.Problem18RestrictedPhase20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18QuadraticPhase20260930
open Mathproof.Problem18FourierCore20260930
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_extend_zero {A : Type*} [AddCommMonoid A]
    (R : AddSubgroup G) (f : R → A) :
    (∑ x : G, if hx : x ∈ R then f ⟨x,hx⟩ else 0) = ∑ x : R, f x := by
  let g : G → A := fun x => if hx : x ∈ R then f ⟨x,hx⟩ else 0
  change (∑ x, g x) = _
  have he : (∑ x, g x) = ∑ x ∈ Finset.univ.filter (fun x : G => x ∈ R), g x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnx
    have hn : x ∉ R := by simpa using hnx
    simp [g, hn]
  rw [he]
  have hs : (∑ x ∈ Finset.univ.filter (fun x : G => x ∈ R), g x) =
      ∑ x : R, g x := Finset.sum_subtype _ (by intro x; simp) _
  rw [hs]
  apply Finset.sum_congr rfl
  intro x _
  simp [g, x.property]

theorem restricted_phase_parseval (R : AddSubgroup G) (f : R → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    (∑ χ : AddChar G ℂ,
      ‖(∑ x : R, f x * χ x) / (Fintype.card R : ℂ)‖ ^ 2) =
      (Fintype.card G : ℝ) / Fintype.card R := by
  let g : G → ℂ := fun x => if hx : x ∈ R then f ⟨x,hx⟩ else 0
  have hs (χ : AddChar G ℂ) : (∑ x : G, g x * χ x) = ∑ x : R, f x * χ x := by
    calc
      _ = ∑ x : G, if hx : x ∈ R then f ⟨x,hx⟩ * χ x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ R <;> simp [g, hx]
      _ = _ := sum_extend_zero R (fun x => f x * χ x)
  have hg : (∑ x : G, ‖g x‖^2) = (Fintype.card R : ℝ) := by
    calc
      _ = ∑ x : G, if hx : x ∈ R then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ R <;> simp [g, hx, hf]
      _ = ∑ _x : R, (1 : ℝ) := sum_extend_zero R (fun _ => 1)
      _ = _ := by simp
  have hp := finite_fourier_parseval g
  simp_rw [hs] at hp
  rw [hg] at hp
  simp_rw [norm_div, div_pow, Complex.norm_natCast]
  rw [← Finset.sum_div, hp]
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Fintype V] [Module K V]

/-- Exact moment over ambient characters after restricting the quadratic phase
to any subspace; no independence or nondegeneracy assumption is imposed. -/
theorem restricted_quadratic_twist_moment (Q : QuadraticForm K V)
    (E : Submodule K V) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ χ : AddChar V ℂ,
      (‖(∑ x : E, ψ (Q x) * χ x) / (Fintype.card E : ℂ)‖ ^ 2)^m) =
      ((Fintype.card V : ℝ) / Fintype.card E) *
        (((Fintype.card K : ℝ) ^
          Module.finrank K (LinearMap.range (Q.comp E.subtype).polarBilin))⁻¹)^(m-1) := by
  have hd (χ : AddChar V ℂ) := quadratic_twist_dichotomy (Q.comp E.subtype) ψ hψ
    (χ.compAddMonoidHom E.subtype.toAddMonoidHom)
  have hp := restricted_phase_parseval E.toAddSubgroup
    (fun x => ψ (Q x)) (fun x => ψ.norm_apply (Q x))
  have hc : Fintype.card E.toAddSubgroup = Fintype.card E :=
    Fintype.card_congr (Equiv.refl _)
  rw [hc] at hp
  calc
    _ = ∑ χ : AddChar V ℂ,
        (‖(∑ x : E, ψ (Q x) * χ x) / (Fintype.card E : ℂ)‖ ^ 2) *
          (((Fintype.card K : ℝ) ^
            Module.finrank K (LinearMap.range (Q.comp E.subtype).polarBilin))⁻¹)^(m-1) := by
      apply Finset.sum_congr rfl
      intro χ _
      exact two_value_power _ _ m hm (hd χ)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1

end Mathproof.Problem18RestrictedPhase20260930
end

-- Module 42/1686: Mathproof.Meta.Problem18CharTwoDiagonal20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Characteristic-two diagonal coefficients parameterize all additive twists.
Consequently the exact surviving-character count applies to actual quadratic
polynomials, not merely an abstract Fourier indexing set. -/
namespace Mathproof.Problem18CharTwoDiagonal20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18QuadraticPhase20260930
open Mathproof.Problem18FourierCore20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

noncomputable def diagonalCharacter (ψ : AddChar K ℂ) (d : Fin n → K) :
    AddChar (Fin n → K) ℂ :=
  ψ.compAddMonoidHom {
    toFun x := ∑ i, d i * (x i)^2
    map_zero' := by simp
    map_add' x y := by
      have hs (a b : K) : (a+b)^2 = a^2+b^2 := map_add (frobenius K 2) a b
      simp [hs, mul_add, Finset.sum_add_distrib] }

noncomputable def diagonalCharacterHom (ψ : AddChar K ℂ) :
    (Fin n → K) →+ AddChar (Fin n → K) ℂ where
  toFun := diagonalCharacter ψ
  map_zero' := by ext x; simp [diagonalCharacter]
  map_add' d e := by
    ext x
    simp [diagonalCharacter, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem diagonalCharacter_eq_one_iff (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (d : Fin n → K) : diagonalCharacter ψ d = 1 ↔ d = 0 := by
  constructor
  · intro hh
    ext i
    apply (trace_character_nondegenerate (K := K) (F := K) ψ hψ (d i)).mp
    intro t
    obtain ⟨u, hu⟩ := surjective_frobenius K 2 t
    change u^2 = t at hu
    have he := congrArg (fun χ : AddChar (Fin n → K) ℂ => χ (Pi.single i u)) hh
    simpa [diagonalCharacter, Pi.single_apply, hu, Algebra.trace_self] using he
  · rintro rfl
    ext x
    simp [diagonalCharacter]

theorem diagonalCharacter_bijective (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective (diagonalCharacter (n := n) ψ) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by rw [AddChar.card_eq]⟩
  intro d e he
  apply sub_eq_zero.mp
  apply (diagonalCharacter_eq_one_iff ψ hψ (d-e)).mp
  change diagonalCharacterHom ψ (d-e) = 0
  rw [map_sub]
  change diagonalCharacter ψ d - diagonalCharacter ψ e = 0
  rw [he, sub_self]

/-- Exact sum over every actual diagonal completion in characteristic two. -/
theorem diagonal_completion_moment (Q : QuadraticForm K (Fin n → K))
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ d : Fin n → K,
      (‖(∑ x : Fin n → K, ψ (Q x + ∑ i, d i*(x i)^2)) /
        (Fintype.card (Fin n → K) : ℂ)‖ ^ 2)^m) =
      (((Fintype.card K : ℝ) ^ Module.finrank K (LinearMap.range Q.polarBilin))⁻¹)^(m-1) := by
  let e := Equiv.ofBijective (diagonalCharacter (n := n) ψ)
    (diagonalCharacter_bijective ψ hψ)
  have ht := quadratic_twist_moment Q ψ hψ m hm
  rw [← Equiv.sum_comp e] at ht
  simpa only [e, Equiv.ofBijective_apply, diagonalCharacter,
    AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddChar.map_add_eq_mul] using ht

end Mathproof.Problem18CharTwoDiagonal20260930
end

-- Module 43/1686: Mathproof.Meta.Problem18PureDiagonal20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PureDiagonal20260930
open scoped BigOperators Matrix
open Classical
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18QuadraticPhase20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def squareCharacter (ψ : AddChar K ℂ) : AddChar K ℂ :=
  ψ.compAddMonoidHom (frobenius K 2).toAddMonoidHom

theorem squareCharacter_ne_one (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    squareCharacter ψ ≠ 1 := by
  intro h
  apply hψ
  ext x
  obtain ⟨y, hy⟩ := surjective_frobenius K 2 x
  have he := congrArg (fun χ : AddChar K ℂ => χ y) h
  simpa [squareCharacter, hy] using he

/-- Exact restriction criterion for a pure characteristic-two square phase. -/
theorem square_linear_sum (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    (L : V →ₗ[K] K) (E : Submodule K V) :
    (∑ x : E, ψ ((L x)^2)) = if E ≤ LinearMap.ker L then (Fintype.card E : ℂ) else 0 := by
  let χ := (squareCharacter ψ).compAddMonoidHom (L.comp E.subtype).toAddMonoidHom
  have he : χ = 1 ↔ E ≤ LinearMap.ker L := by
    have hc := character_detects_linear_map (squareCharacter ψ)
      (squareCharacter_ne_one ψ hψ) (L.comp E.subtype)
    constructor
    · intro h x hx
      have hh : L.comp E.subtype = 0 := hc.mp (by
        intro y
        exact congrArg (fun χ : AddChar E ℂ => χ y) h)
      exact congrArg (fun f : E →ₗ[K] K => f ⟨x,hx⟩) hh
    · intro h
      ext x
      change ψ ((L x)^2) = 1
      have hx : L x = 0 := h x.property
      simp [hx]
  have hs := character_sum χ
  change (∑ x : E, ψ ((L x)^2)) = if χ = 1 then (Fintype.card E : ℂ) else 0 at hs
  simpa only [he] using hs

/-- A vector annihilates a matrix kernel exactly when it lies in the transpose range. -/
theorem dot_annihilates_kernel_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι K) (c : ι → K) :
    (∀ x ∈ LinearMap.ker M.mulVecLin, dotProduct c x = 0) ↔
      c ∈ LinearMap.range Mᵀ.mulVecLin := by
  constructor
  · intro hc
    have hmem : dotProductEquiv K ι c ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr hc
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    let v := (dotProductEquiv K κ).symm φ
    refine ⟨v, ?_⟩
    apply (dotProductEquiv K ι).injective
    apply LinearMap.ext
    intro x
    have he := congrArg (fun L : Module.Dual K (ι → K) => L x) hφ
    change φ (M *ᵥ x) = dotProduct c x at he
    change dotProduct (Mᵀ *ᵥ v) x = dotProduct c x
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
    have hv : dotProduct v (M *ᵥ x) = φ (M *ᵥ x) :=
      congrArg (fun L : Module.Dual K (κ → K) => L (M *ᵥ x))
        ((dotProductEquiv K κ).apply_symm_apply φ)
    exact hv.trans he
  · rintro ⟨v, rfl⟩ x hx
    change dotProduct (Mᵀ *ᵥ v) x = 0
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
    change M *ᵥ x = 0 at hx
    rw [hx, dotProduct_zero]

noncomputable def rootCoefficients {ι : Type*} (d : ι → K) : ι → K :=
  fun i => (frobeniusEquiv K 2).symm (d i)

@[simp] theorem rootCoefficients_sq {ι : Type*} (d : ι → K) (i : ι) :
    (rootCoefficients d i)^2 = d i := frobeniusEquiv_symm_pow_p K 2 (d i)

theorem diagonal_eq_square_dot {ι : Type*} [Fintype ι] (d x : ι → K) :
    (∑ i, d i*(x i)^2) = (dotProduct (rootCoefficients d) x)^2 := by
  change _ = frobenius K 2 (∑ i, rootCoefficients d i * x i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change d i*(x i)^2 = (rootCoefficients d i)^2*(x i)^2
  rw [rootCoefficients_sq]

/-- The actual diagonal phase on a matrix kernel is supported exactly when
its inverse-Frobenius coefficient vector belongs to the row space. -/
theorem pure_diagonal_kernel_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι K) (d : ι → K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ x : LinearMap.ker M.mulVecLin, ψ (∑ i, d i*(x.val i)^2)) =
      if rootCoefficients d ∈ LinearMap.range Mᵀ.mulVecLin then
        (Fintype.card (LinearMap.ker M.mulVecLin) : ℂ) else 0 := by
  simp_rw [diagonal_eq_square_dot]
  have hs := square_linear_sum ψ hψ (dotProductEquiv K ι (rootCoefficients d))
    (LinearMap.ker M.mulVecLin)
  have he : LinearMap.ker M.mulVecLin ≤
      LinearMap.ker (dotProductEquiv K ι (rootCoefficients d)) ↔
      rootCoefficients d ∈ LinearMap.range Mᵀ.mulVecLin :=
    dot_annihilates_kernel_iff M (rootCoefficients d)
  rw [he] at hs
  exact hs

end Mathproof.Problem18PureDiagonal20260930
end

-- Module 44/1686: Mathproof.Meta.Problem18RandomRange20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Meta.Problem18RandomRange20260930

open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K]

set_option backward.isDefEq.respectTransparency false in
private theorem full_row_rank_iff_independent_m0043 {d : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin d) ι K) :
    M.rank = d ↔ LinearIndependent K M := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_fin, Set.finrank]
  change M.rank = d ↔ d = Module.finrank K (Submodule.span K (Set.range M.row))
  rw [← Matrix.rank_eq_finrank_span_row]
  exact eq_comm

/-- Exact full-row-rank count with an arbitrary finite column index. -/
theorem fullRowRank_card {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : d ≤ Fintype.card ι) :
    Nat.card {M : Matrix (Fin d) ι K // M.rank = d} =
      ∏ a : Fin d, (Fintype.card K ^ Fintype.card ι -
        Fintype.card K ^ a.val) := by
  let e : {M : Matrix (Fin d) ι K // M.rank = d} ≃
      {M : Fin d → ι → K // LinearIndependent K M} :=
    Equiv.subtypeEquivRight (fun M => full_row_rank_iff_independent_m0043 M)
  rw [Nat.card_congr e]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    (card_linearIndependent (K := K) (V := ι → K)
      (by simpa only [Module.finrank_fintype_fun_eq_card] using hd))

/-- The quarter lower bound for full-row-rank density, transported from the
standard `Fin` column model to an arbitrary finite column index. -/
theorem fullRowRank_density_ge_quarter {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : d ≤ Fintype.card ι) :
    (1 / 4 : ℝ) ≤
      (Nat.card {M : Matrix (Fin d) ι K // M.rank = d} : ℝ) /
        Nat.card (Matrix (Fin d) ι K) := by
  have h := Mathproof.Problem18RankDensity20260929.fullRowRank_density_ge_quarter
    (K := K) (d := d) (n := Fintype.card ι) hd
  rw [fullRowRank_card (K := K) (ι := Fin (Fintype.card ι))
    (by simpa using hd)] at h
  rw [fullRowRank_card (K := K) (ι := ι) hd]
  have hcard : Nat.card (Matrix (Fin d) ι K) =
      Fintype.card K ^ (d * Fintype.card ι) := by
    change Nat.card (Fin d → ι → K) = _
    rw [Nat.card_fun, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← pow_mul, Nat.mul_comm]
  have hcardFin : Nat.card (Matrix (Fin d) (Fin (Fintype.card ι)) K) =
      Fintype.card K ^ (d * Fintype.card ι) := by
    change Nat.card (Fin d → Fin (Fintype.card ι) → K) = _
    rw [Nat.card_fun, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← pow_mul, Nat.mul_comm]
  rw [hcardFin] at h
  rw [hcard]
  simpa only [Fintype.card_fin] using h

/-- Evaluation of the rows of a matrix against a fixed coefficient vector. -/
noncomputable def rowCombination {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → K) : Matrix (Fin d) ι K →ₗ[K] (ι → K) where
  toFun M j := ∑ i, M i j * v i
  map_add' M N := by
    ext j
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' a M := by
    ext j
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Pi.smul_apply]
    rw [Finset.mul_sum]

omit [Fintype K] in theorem rowCombination_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → K) (M : Matrix (Fin d) ι K) :
    rowCombination v M = M.transpose.mulVecLin v := by
  rfl

omit [Fintype K] in theorem rowCombination_surjective {d : ℕ} {ι : Type*} [Fintype ι]
    {v : Fin d → K} (hv : v ≠ 0) : Function.Surjective (rowCombination (ι := ι) v) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    contrapose! hv
    exact funext hv
  intro y
  refine ⟨fun i' j => if i' = i then y j / v i else 0, ?_⟩
  ext j
  simp [rowCombination, hi]

/-- Every fiber of evaluation at a nonzero row coefficient has the expected
codimension `card ι`. -/
theorem rowCombination_fiber_card {d : ℕ} {ι : Type*} [Fintype ι]
    {v : Fin d → K} (hv : v ≠ 0) (c : ι → K) :
    Nat.card {M : Matrix (Fin d) ι K // rowCombination v M = c} =
      Nat.card K ^ (d * Fintype.card ι - Fintype.card ι) := by
  classical
  let L := rowCombination (K := K) (ι := ι) v
  have hsurj : Function.Surjective L := rowCombination_surjective hv
  let e := L.toAddMonoidHom.fiberEquivKerOfSurjective hsurj c
  have hcard : Nat.card {M : Matrix (Fin d) ι K // L M = c} =
      Nat.card L.ker := Nat.card_congr e
  rw [hcard, Module.natCard_eq_pow_finrank (K := K) (V := L.ker)]
  congr 1
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdomain : Module.finrank K (Matrix (Fin d) ι K) =
      d * Fintype.card ι := by
    change Module.finrank K (Fin d → ι → K) = d * Fintype.card ι
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  have hrank := L.finrank_range_add_finrank_ker
  rw [hrange, finrank_top] at hrank
  rw [Module.finrank_fintype_fun_eq_card, hdomain] at hrank
  omega

/-- Union bound over all nonzero row coefficients.  This is the numerator
count used for the conditional full-row-rank probability. -/
theorem fixed_nonzero_mem_transpose_range_card_le
    {d : ℕ} {ι : Type*} [Fintype ι] {c : ι → K} (hc : c ≠ 0) :
    Nat.card {M : Matrix (Fin d) ι K //
        M.rank = d ∧ c ∈ LinearMap.range M.transpose.mulVecLin} ≤
      (Nat.card K ^ d - 1) *
        Nat.card K ^ (d * Fintype.card ι - Fintype.card ι) := by
  classical
  let Bad := {M : Matrix (Fin d) ι K //
    M.rank = d ∧ c ∈ LinearMap.range M.transpose.mulVecLin}
  let chooseV : Bad → (Fin d → K) := fun M => Classical.choose M.property.2
  have chooseV_spec (M : Bad) : M.val.transpose.mulVecLin (chooseV M) = c :=
    Classical.choose_spec M.property.2
  have chooseV_ne (M : Bad) : chooseV M ≠ 0 := by
    intro hv
    apply hc
    rw [← chooseV_spec M, hv]
    simp
  let Target := Σ v : {v : Fin d → K // v ≠ 0},
    {M : Matrix (Fin d) ι K // rowCombination v.val M = c}
  let f : Bad → Target := fun M =>
    ⟨⟨chooseV M, chooseV_ne M⟩,
      ⟨M.val, by simpa only [rowCombination_apply] using chooseV_spec M⟩⟩
  let recover : Target → Matrix (Fin d) ι K := fun z => z.2.val
  have hrecover (M : Bad) : recover (f M) = M.val := rfl
  have hf : Function.Injective f := by
    intro M N hMN
    apply Subtype.ext
    rw [← hrecover M, ← hrecover N, hMN]
  calc
    Nat.card Bad ≤ Nat.card Target := Nat.card_le_card_of_injective f hf
    _ = ∑ v : {v : Fin d → K // v ≠ 0},
        Nat.card {M : Matrix (Fin d) ι K // rowCombination v.val M = c} :=
      Nat.card_sigma
    _ = ∑ _v : {v : Fin d → K // v ≠ 0},
        Nat.card K ^ (d * Fintype.card ι - Fintype.card ι) := by
      apply Finset.sum_congr rfl
      intro v _
      exact rowCombination_fiber_card v.property c
    _ = Nat.card {v : Fin d → K // v ≠ 0} *
        Nat.card K ^ (d * Fintype.card ι - Fintype.card ι) := by simp
    _ = (Nat.card K ^ d - 1) *
        Nat.card K ^ (d * Fintype.card ι - Fintype.card ι) := by
      congr 1
      rw [Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun v : Fin d → K => v = 0)]
      simp [Nat.card_eq_fintype_card]

/-- Conditional uniform probability that a fixed nonzero vector belongs to
the row space of a full-row-rank matrix. -/
theorem fixed_nonzero_mem_transpose_range_probability_le
    {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : d ≤ Fintype.card ι) {c : ι → K} (hc : c ≠ 0) :
    (Nat.card {M : Matrix (Fin d) ι K //
        M.rank = d ∧ c ∈ LinearMap.range M.transpose.mulVecLin} : ℝ) /
        Nat.card {M : Matrix (Fin d) ι K // M.rank = d} ≤
      4 * (Fintype.card K : ℝ) ^ d /
        (Fintype.card K : ℝ) ^ Fintype.card ι := by
  classical
  by_cases hd0 : d = 0
  · subst d
    have hEmpty : IsEmpty {M : Matrix (Fin 0) ι K //
        M.rank = 0 ∧ c ∈ LinearMap.range M.transpose.mulVecLin} := by
      constructor
      intro M
      rcases M.property.2 with ⟨v, hv⟩
      apply hc
      simpa [Subsingleton.elim v 0] using hv.symm
    have hevent : Nat.card {M : Matrix (Fin 0) ι K //
        M.rank = 0 ∧ c ∈ LinearMap.range M.transpose.mulVecLin} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hEmpty)
    rw [hevent]
    simp only [Nat.cast_zero, zero_div]
    positivity
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  let qN : ℕ := Nat.card K
  let q : ℝ := Fintype.card K
  let N : ℕ := Fintype.card ι
  let A : ℕ := Nat.card {M : Matrix (Fin d) ι K //
    M.rank = d ∧ c ∈ LinearMap.range M.transpose.mulVecLin}
  let F : ℕ := Nat.card {M : Matrix (Fin d) ι K // M.rank = d}
  have hcount := fixed_nonzero_mem_transpose_range_card_le (K := K) (d := d) hc
  have hcount' : A ≤ qN ^ d * qN ^ (d * N - N) := by
    exact hcount.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hqcast : (qN : ℝ) = q := by simp [qN, q, Nat.card_eq_fintype_card]
  have hA0 : (A : ℝ) ≤ (qN : ℝ) ^ d * (qN : ℝ) ^ (d * N - N) := by
    exact_mod_cast hcount'
  have hA : (A : ℝ) ≤ q ^ d * q ^ (d * N - N) := by
    simpa only [hqcast] using hA0
  have hden := fullRowRank_density_ge_quarter (K := K) hd
  have htotal : Nat.card (Matrix (Fin d) ι K) = qN ^ (d * N) := by
    simp [qN, N, Matrix, Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm]
  rw [htotal, Nat.cast_pow, hqcast] at hden
  change (1 / 4 : ℝ) ≤ (F : ℝ) / q ^ (d * N) at hden
  have hq : 0 < q := by dsimp [q]; positivity
  have hbase : q ^ (d * N) / 4 ≤ (F : ℝ) := by
    have hpow : 0 ≤ q ^ (d * N) := (pow_nonneg hq.le _)
    calc
      q ^ (d * N) / 4 = (1 / 4) * q ^ (d * N) := by ring
      _ ≤ ((F : ℝ) / q ^ (d * N)) * q ^ (d * N) :=
        mul_le_mul_of_nonneg_right hden hpow
      _ = (F : ℝ) := by field_simp
  have hbasepos : 0 < q ^ (d * N) / 4 := by positivity
  have hFpos : 0 < (F : ℝ) := hbasepos.trans_le hbase
  have hNle : N ≤ d * N := by
    simpa only [one_mul] using
      Nat.mul_le_mul_right N (Nat.one_le_iff_ne_zero.mpr hd0)
  change (A : ℝ) / (F : ℝ) ≤ 4 * q ^ d / q ^ N
  calc
    (A : ℝ) / (F : ℝ) ≤ (q ^ d * q ^ (d * N - N)) / (F : ℝ) :=
      div_le_div_of_nonneg_right hA hFpos.le
    _ ≤ (q ^ d * q ^ (d * N - N)) / (q ^ (d * N) / 4) := by
      exact div_le_div_of_nonneg_left (by positivity) hbasepos hbase
    _ = 4 * q ^ d / q ^ N := by
      rw [pow_sub₀ q hq.ne' hNle]
      field_simp

end Mathproof.Meta.Problem18RandomRange20260930
end

-- Module 45/1686: Mathproof.Meta.Problem18PureDiagonalAverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PureDiagonalAverage20260930
open scoped BigOperators Matrix
open Classical
open Mathproof.Problem18PureDiagonal20260930
open Mathproof.Meta.Problem18RandomRange20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem rootCoefficients_ne_zero {ι : Type*} {d : ι → K} (hd : d ≠ 0) :
    rootCoefficients d ≠ 0 := by
  intro h
  apply hd
  funext i
  have hi := congrFun h i
  have hs := rootCoefficients_sq d i
  rw [hi] at hs
  simpa using hs.symm

noncomputable def diagonalWeight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : AddChar K ℂ) (M : Matrix κ ι K) (z : ι → K) (m : ℕ) : ℝ :=
  (‖(∑ x : LinearMap.ker M.mulVecLin, ψ (∑ i, z i*(x.val i)^2)) /
    (Fintype.card (LinearMap.ker M.mulVecLin) : ℂ)‖^2)^m

set_option maxHeartbeats 800000 in
/-- Every positive moment of a pure-diagonal coefficient is its activation indicator. -/
theorem diagonalWeight_eq_indicator {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (M : Matrix κ ι K) (z : ι → K) (m : ℕ) (hm : 1 ≤ m) :
    diagonalWeight ψ M z m =
      if rootCoefficients z ∈ LinearMap.range Mᵀ.mulVecLin then 1 else 0 := by
  letI : DecidableEq ι := Classical.decEq ι
  letI : DecidableEq κ := Classical.decEq κ
  unfold diagonalWeight
  let S : ℂ := ∑ x : LinearMap.ker M.mulVecLin, ψ (∑ i, z i * (x.val i) ^ 2)
  have hS : S = if rootCoefficients z ∈ LinearMap.range Mᵀ.mulVecLin then
      (Fintype.card (LinearMap.ker M.mulVecLin) : ℂ) else 0 := by
    dsimp [S]
    exact pure_diagonal_kernel_sum M z ψ hψ
  have hgoal :
      (‖S / (Fintype.card (LinearMap.ker M.mulVecLin) : ℂ)‖ ^ 2) ^ m =
        if rootCoefficients z ∈ LinearMap.range Mᵀ.mulVecLin then 1 else 0 := by
    rw [hS]
    have hc : (Fintype.card (LinearMap.ker M.mulVecLin) : ℂ) ≠ 0 :=
      by exact_mod_cast (Fintype.card_ne_zero (α := LinearMap.ker M.mulVecLin))
    split_ifs
    · rw [div_self hc]
      simp
    · simp [(show m ≠ 0 by omega)]
  simpa only [S] using hgoal

abbrev ConstraintSample (K : Type*) [Field K] (d : ℕ) (ι : Type*) [Fintype ι] :=
  {M : Matrix (Fin d) ι K // M.rank = d}

/-- Averaging a genuine diagonal Fourier coefficient over full-rank constraints. -/
theorem fixed_diagonal_moment_average_le {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hd : d ≤ Fintype.card ι) (z : ι → K) (hz : z ≠ 0)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ M : ConstraintSample K d ι, diagonalWeight ψ M.val z m) /
      Nat.card (ConstraintSample K d ι) ≤
        4 * (Fintype.card K : ℝ)^d / (Fintype.card K : ℝ)^(Fintype.card ι) := by
  let P (M : ConstraintSample K d ι) := rootCoefficients z ∈ LinearMap.range M.valᵀ.mulVecLin
  let e : {M : ConstraintSample K d ι // P M} ≃
      {M : Matrix (Fin d) ι K // M.rank = d ∧ rootCoefficients z ∈ LinearMap.range Mᵀ.mulVecLin} :=
    { toFun := fun M => ⟨M.val.val, M.val.property, M.property⟩
      invFun := fun M => ⟨⟨M.val, M.property.1⟩, M.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Nat.card_congr e
  have hs : (∑ M : ConstraintSample K d ι, diagonalWeight ψ M.val z m) =
      (Nat.card {M : Matrix (Fin d) ι K // M.rank = d ∧
        rootCoefficients z ∈ LinearMap.range Mᵀ.mulVecLin} : ℝ) := by
    simp_rw [diagonalWeight_eq_indicator ψ hψ _ z m hm]
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [P]
  rw [hs]
  exact fixed_nonzero_mem_transpose_range_probability_le hd (rootCoefficients_ne_zero hz)

/-- The complete nontrivial rank-zero contribution for repeated row blocks.
This is an average over the full-rank constraint sample, with no independence
assumption after conditioning. -/
theorem repeated_pure_diagonal_energy_average_le (a b d : ℕ) (i₀ : Fin a)
    (hd : d ≤ a*b) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ M : ConstraintSample K d (Fin a × Fin b),
      ∑ z : {z : Fin b → K // z ≠ 0},
        diagonalWeight ψ M.val (fun ij => z.val ij.2) m) /
      Nat.card (ConstraintSample K d (Fin a × Fin b)) ≤
        4 * (Fintype.card K : ℝ)^(b+d) / (Fintype.card K : ℝ)^(a*b) := by
  let C : ℝ := 4 * (Fintype.card K : ℝ)^d / (Fintype.card K : ℝ)^(a*b)
  have hp (z : {z : Fin b → K // z ≠ 0}) :
      (∑ M : ConstraintSample K d (Fin a × Fin b),
        diagonalWeight ψ M.val (fun ij => z.val ij.2) m) /
        Nat.card (ConstraintSample K d (Fin a × Fin b)) ≤ C := by
    have hz : (fun ij : Fin a × Fin b => z.val ij.2) ≠ 0 := by
      intro he
      apply z.property
      funext j
      exact congrFun he (i₀,j)
    have ht := fixed_diagonal_moment_average_le (K := K)
      (ι := Fin a × Fin b) (d := d) (by simpa using hd)
      (fun ij => z.val ij.2) hz ψ hψ m hm
    simpa only [Fintype.card_prod, Fintype.card_fin] using ht
  have hc : (Fintype.card {z : Fin b → K // z ≠ 0} : ℝ) ≤
      (Fintype.card K : ℝ)^b := by
    have hh := Fintype.card_subtype_le (fun z : Fin b → K => z ≠ 0)
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      (show (Fintype.card {z : Fin b → K // z ≠ 0} : ℝ) ≤
        Fintype.card (Fin b → K) from by exact_mod_cast hh)
  calc
    _ = ∑ z : {z : Fin b → K // z ≠ 0},
        (∑ M : ConstraintSample K d (Fin a × Fin b),
          diagonalWeight ψ M.val (fun ij => z.val ij.2) m) /
          Nat.card (ConstraintSample K d (Fin a × Fin b)) := by
      rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ _z : {z : Fin b → K // z ≠ 0}, C := Finset.sum_le_sum (fun z _ => hp z)
    _ = (Fintype.card {z : Fin b → K // z ≠ 0} : ℝ) * C := by simp
    _ ≤ (Fintype.card K : ℝ)^b * C := mul_le_mul_of_nonneg_right hc (by dsimp [C]; positivity)
    _ = _ := by dsimp [C]; rw [pow_add]; ring

end Mathproof.Problem18PureDiagonalAverage20260930
end

-- Module 46/1686: Mathproof.Meta.Problem18RestrictedActivation20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact activation counts after arbitrary linear restrictions. -/
namespace Mathproof.Problem18RestrictedActivation20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18QuadraticPhase20260930
open Mathproof.Problem18RestrictedPhase20260930
open Mathproof.Problem18CharTwoDiagonal20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Fintype V] [Module K V]

theorem subspace_card_ratio (E : Submodule K V) :
    (Fintype.card V : ℝ) / Fintype.card E =
      (Fintype.card K : ℝ)^(Module.finrank K V - Module.finrank K E) := by
  rw [Module.card_eq_pow_finrank (K := K) (V := V),
    Module.card_eq_pow_finrank (K := K) (V := E)]
  simp only [Nat.cast_pow, div_eq_mul_inv]
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (pow_sub₀ _ hq E.finrank_le).symm

/-- Exact number of ambient characters surviving restriction, with the
codimension contribution retained. -/
theorem restricted_twist_support_card (Q : QuadraticForm K V)
    (E : Submodule K V) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (Finset.univ.filter (fun χ : AddChar V ℂ =>
      ‖(∑ x : E, ψ (Q x) * χ x) / (Fintype.card E : ℂ)‖ ^ 2 ≠ 0)).card =
      Fintype.card K ^ (Module.finrank K V - Module.finrank K E +
        Module.finrank K (LinearMap.range (Q.comp E.subtype).polarBilin)) := by
  let a (χ : AddChar V ℂ) : ℝ :=
    ‖(∑ x : E, ψ (Q x) * χ x) / (Fintype.card E : ℂ)‖ ^ 2
  let r := Module.finrank K (LinearMap.range (Q.comp E.subtype).polarBilin)
  have hd (χ : AddChar V ℂ) :
      a χ = if a χ ≠ 0 then ((Fintype.card K : ℝ)^r)⁻¹ else 0 := by
    have h := quadratic_twist_dichotomy (Q.comp E.subtype) ψ hψ
      (χ.compAddMonoidHom E.subtype.toAddMonoidHom)
    change a χ = 0 ∨ a χ = ((Fintype.card K : ℝ)^r)⁻¹ at h
    split_ifs with hz
    · exact h.resolve_left hz
    · exact not_ne_iff.mp hz
  have hp := restricted_quadratic_twist_moment Q E ψ hψ 1 (by decide)
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at hp
  rw [subspace_card_ratio E] at hp
  have he : ((Finset.univ.filter (fun χ : AddChar V ℂ => a χ ≠ 0)).card : ℝ) *
      ((Fintype.card K : ℝ)^r)⁻¹ =
      (Fintype.card K : ℝ)^(Module.finrank K V - Module.finrank K E) := by
    calc
      _ = ∑ χ, a χ := by
        symm
        calc
          _ = ∑ χ : AddChar V ℂ, if a χ ≠ 0 then ((Fintype.card K : ℝ)^r)⁻¹ else 0 :=
            Finset.sum_congr rfl (fun χ _ => hd χ)
          _ = _ := by simp [Finset.sum_ite]
      _ = _ := hp
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc := (div_eq_iff (pow_ne_zero r hq)).mp
    (show ((Finset.univ.filter (fun χ : AddChar V ℂ => a χ ≠ 0)).card : ℝ) /
      (Fintype.card K : ℝ)^r =
      (Fintype.card K : ℝ)^(Module.finrank K V - Module.finrank K E) by
        simpa only [div_eq_mul_inv] using he)
  rw [← pow_add] at hc
  exact_mod_cast hc

end Mathproof.Problem18RestrictedActivation20260930
end

-- Module 47/1686: Mathproof.Meta.Problem18RepeatedDiagonal20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RepeatedDiagonal20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18RestrictedActivation20260930
open Mathproof.Problem18CharTwoDiagonal20260930

variable {K : Type*} [Field K] [Fintype K]

/-- Pulling back a subspace cannot increase its codimension. -/
theorem codim_comap_le {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : V →ₗ[K] W) (E : Submodule K W) :
    Module.finrank K V - Module.finrank K (E.comap f) ≤
      Module.finrank K W - Module.finrank K E := by
  have hr := (E.mkQ.comp f).finrank_range_add_finrank_ker
  have hb := (LinearMap.range (E.mkQ.comp f)).finrank_le
  have he := E.finrank_quotient_add_finrank
  have hk : LinearMap.ker (E.mkQ.comp f) = E.comap f := by
    ext x
    simp
  rw [hk] at hr
  omega

/-- A radical loses at most the ambient codimension under any linear pullback. -/
theorem radical_intersection_codim_le {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (Q : QuadraticForm K V)
    (f : V →ₗ[K] W) (E : Submodule K W) :
    Module.finrank K V - Module.finrank K ↥(LinearMap.ker Q.polarBilin ⊓ E.comap f) ≤
      Module.finrank K (LinearMap.range Q.polarBilin) +
        (Module.finrank K W - Module.finrank K E) := by
  have h1 := codim_comap_le f E
  have h2 := Q.polarBilin.finrank_range_add_finrank_ker
  have h3 := (LinearMap.ker Q.polarBilin).finrank_sup_add_finrank_inf_eq (E.comap f)
  have h4 := (LinearMap.ker Q.polarBilin ⊔ E.comap f).finrank_le
  have h5 := (E.comap f).finrank_le
  omega

variable [CharP K 2] {n : ℕ}

noncomputable def completion (Q : QuadraticForm K (Fin n → K))
    (d x : Fin n → K) : K := Q x + ∑ j, d j * (x j)^2

@[simp] theorem completion_zero (Q : QuadraticForm K (Fin n → K))
    (d : Fin n → K) : completion Q d 0 = 0 := by simp [completion]

theorem completion_add_radical (Q : QuadraticForm K (Fin n → K))
    (d x h : Fin n → K) (hh : h ∈ LinearMap.ker Q.polarBilin) :
    completion Q d (x+h) = completion Q d x + completion Q d h := by
  have hp : QuadraticMap.polar Q x h = 0 := by
    rw [QuadraticMap.polar_comm]
    exact congrArg (fun L : (Fin n → K) →ₗ[K] K => L x) hh
  have hs (a b : K) : (a+b)^2 = a^2+b^2 := map_add (frobenius K 2) a b
  unfold completion
  rw [QuadraticMap.map_add Q x h, hp]
  simp only [add_zero, Pi.add_apply, hs, mul_add, Finset.sum_add_distrib]
  ring

/-- Nonzero finite sums force every scalar translation multiplier to be one. -/
theorem translation_multiplier_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (h : G) (c : ℂ) (hs : (∑ x, f x) ≠ 0)
    (ht : ∀ x, f (x+h) = f x*c) : c = 1 := by
  have he : (∑ x, f x)*c = ∑ x, f x := by
    calc
      _ = ∑ x, f (x+h) := by simp_rw [ht]; rw [Finset.sum_mul]
      _ = _ := Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  exact mul_left_cancel₀ hs (he.trans (mul_one _).symm)

/-- Exact support count on a subspace of the polar radical. -/
theorem radical_diagonal_support_card (Q : QuadraticForm K (Fin n → K))
    (S : Submodule K (Fin n → K)) (hS : S ≤ LinearMap.ker Q.polarBilin)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (Finset.univ.filter (fun d : Fin n → K =>
      ‖(∑ x : S, ψ (completion Q d x)) / (Fintype.card S : ℂ)‖^2 ≠ 0)).card =
      Fintype.card K ^ (n - Module.finrank K S) := by
  have hz : (Q.comp S.subtype).polarBilin = 0 := by
    ext x y
    exact congrArg (fun L : (Fin n → K) →ₗ[K] K => L y) (hS x.property)
  let e := Equiv.ofBijective (diagonalCharacter (n := n) ψ)
    (diagonalCharacter_bijective ψ hψ)
  let P (d : Fin n → K) :=
    ‖(∑ x : S, ψ (completion Q d x)) / (Fintype.card S : ℂ)‖^2 ≠ 0
  let T (χ : AddChar (Fin n → K) ℂ) :=
    ‖(∑ x : S, ψ (Q x) * χ x) / (Fintype.card S : ℂ)‖^2 ≠ 0
  have hPT (d : Fin n → K) : P d ↔ T (e d) := by
    simp only [P, T, completion, e, Equiv.ofBijective_apply, diagonalCharacter,
      AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddChar.map_add_eq_mul]
  have hc := Fintype.card_congr (Equiv.subtypeEquiv e hPT)
  simp only [Fintype.card_subtype] at hc
  have he := restricted_twist_support_card Q S ψ hψ
  rw [hz, LinearMap.range_zero, finrank_bot, add_zero] at he
  simp only [
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  exact hc.trans he

/-- Restricting a repeated-block quadratic phase activates at most q^(r+d)
base diagonals, independently of the number of repeated rows. -/
theorem repeated_diagonal_support_le {a : ℕ} (i₀ : Fin a)
    (Q : QuadraticForm K (Fin n → K))
    (E : Submodule K (Fin a → Fin n → K))
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (Finset.univ.filter (fun d : Fin n → K =>
      (∑ x : E, ψ (∑ i, completion Q d (x.val i))) ≠ 0)).card ≤
      Fintype.card K ^ (Module.finrank K (LinearMap.range Q.polarBilin) +
        (a*n - Module.finrank K E)) := by
  let f : (Fin n → K) →ₗ[K] (Fin a → Fin n → K) := LinearMap.single K (fun _ : Fin a => Fin n → K) i₀
  let S := LinearMap.ker Q.polarBilin ⊓ E.comap f
  have hsub : S ≤ LinearMap.ker Q.polarBilin := inf_le_left
  have hcount := radical_diagonal_support_card Q S hsub ψ hψ
  have hincl : Finset.univ.filter (fun d : Fin n → K =>
      (∑ x : E, ψ (∑ i, completion Q d (x.val i))) ≠ 0) ⊆
      Finset.univ.filter (fun d : Fin n → K =>
        ‖(∑ x : S, ψ (completion Q d x)) / (Fintype.card S : ℂ)‖^2 ≠ 0) := by
    intro d hd
    have hn := (Finset.mem_filter.mp hd).2
    have hone (h : S) : ψ (completion Q d h) = 1 := by
      let hE : E := ⟨f h, h.property.2⟩
      apply translation_multiplier_eq_one
        (fun x : E => ψ (∑ i, completion Q d (x.val i))) hE _ hn
      intro x
      have hr (i : Fin a) : f h i ∈ LinearMap.ker Q.polarBilin := by
        by_cases hi : i = i₀
        · subst i; simpa [f] using h.property.1
        · simp [f, LinearMap.single_apply, Pi.single_eq_of_ne hi]
      have he : (∑ i, completion Q d (x.val i + f h i)) =
          (∑ i, completion Q d (x.val i)) + completion Q d h := by
        simp_rw [completion_add_radical Q d _ _ (hr _), Finset.sum_add_distrib]
        congr 1
        simp [f, LinearMap.single_apply, Pi.single_apply, apply_ite]
      change ψ (∑ i, completion Q d (x.val i + f h i)) = _
      rw [he, AddChar.map_add_eq_mul]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hc]
  have hb := radical_intersection_codim_le Q f E
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hb
  calc
    _ ≤ _ := Finset.card_le_card hincl
    _ = Fintype.card K ^ (n - Module.finrank K S) := hcount
    _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos hb

end Mathproof.Problem18RepeatedDiagonal20260930
end

-- Module 48/1686: Mathproof.Meta.Problem18RepeatedQuadratic20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RepeatedQuadratic20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18QuadraticPhase20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The radical of a direct sum is the product of its radicals, in every characteristic. -/
theorem mem_pi_radical_iff {a : ℕ} (Q : QuadraticForm K V) (x : Fin a → V) :
    x ∈ LinearMap.ker (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin ↔
      ∀ i, x i ∈ LinearMap.ker Q.polarBilin := by
  constructor
  · intro hx i
    apply LinearMap.ext
    intro y
    have h := congrArg (fun L : (Fin a → V) →ₗ[K] K => L (Pi.single i y)) hx
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.Ring.polar_pi,
      LinearMap.zero_apply] at h
    have he : (∑ j, QuadraticMap.polar Q (x j) ((Pi.single i y : Fin a → V) j)) =
        QuadraticMap.polar Q (x i) y := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji]
        simp [QuadraticMap.polar]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    rw [he] at h
    exact h
  · intro hx
    apply LinearMap.ext
    intro y
    change QuadraticMap.polar (QuadraticMap.pi (fun _ : Fin a => Q)) x y = 0
    rw [QuadraticMap.Ring.polar_pi]
    apply Finset.sum_eq_zero
    intro i _
    exact congrArg (fun L : V →ₗ[K] K => L (y i)) (hx i)

noncomputable def piRadicalEquiv (Q : QuadraticForm K V) (a : ℕ) :
    LinearMap.ker (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin ≃ₗ[K]
      (Fin a → LinearMap.ker Q.polarBilin) where
  toFun x i := ⟨x.val i, (mem_pi_radical_iff Q x.val).mp x.property i⟩
  invFun y := ⟨fun i => (y i).val, (mem_pi_radical_iff Q _).mpr (fun i => (y i).property)⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Repeating a quadratic block a times multiplies its polar rank by a. -/
theorem pi_polar_rank [FiniteDimensional K V] (Q : QuadraticForm K V) (a : ℕ) :
    Module.finrank K (LinearMap.range (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin) =
      a * Module.finrank K (LinearMap.range Q.polarBilin) := by
  have hk := (piRadicalEquiv Q a).finrank_eq
  have h1 := (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin.finrank_range_add_finrank_ker
  have h2 := Q.polarBilin.finrank_range_add_finrank_ker
  rw [hk] at h1
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  nlinarith

variable [Fintype K] [CharP K 2] {n : ℕ}

noncomputable def completedForm (Q : QuadraticForm K (Fin n → K))
    (d : Fin n → K) : QuadraticForm K (Fin n → K) :=
  Q + ∑ j, d j • QuadraticMap.proj j j

@[simp] theorem completedForm_apply (Q : QuadraticForm K (Fin n → K))
    (d x : Fin n → K) : completedForm Q d x = completion Q d x := by
  simp [completedForm, completion, QuadraticMap.sum_apply, pow_two]

/-- Diagonal completion leaves the polar form unchanged in characteristic two. -/
theorem completedForm_polar (Q : QuadraticForm K (Fin n → K)) (d : Fin n → K) :
    (completedForm Q d).polarBilin = Q.polarBilin := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hs (a b : K) : (a+b)^2 = a^2+b^2 := map_add (frobenius K 2) a b
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    completedForm_apply, completion, Pi.add_apply, hs, mul_add, Finset.sum_add_distrib]
  ring

theorem repeated_completed_polar (Q : QuadraticForm K (Fin n → K))
    (d : Fin n → K) (a : ℕ) :
    (QuadraticMap.pi (fun _ : Fin a => completedForm Q d)).polarBilin =
      (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin := by
  simp only [QuadraticMap.Ring.polarBilin_pi, completedForm_polar]

/-- All diagonal completions have the same restricted polar rank; each
normalized Fourier square is zero or exactly the reciprocal rank power. -/
theorem repeated_diagonal_dichotomy {a : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (E : Submodule K (Fin a → Fin n → K))
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (d : Fin n → K) :
    ‖(∑ x : E, ψ (∑ i, completion Q d (x.val i))) / (Fintype.card E : ℂ)‖^2 = 0 ∨
    ‖(∑ x : E, ψ (∑ i, completion Q d (x.val i))) / (Fintype.card E : ℂ)‖^2 =
      ((Fintype.card K : ℝ)^
        Module.finrank K (LinearMap.range
          ((QuadraticMap.pi (fun _ : Fin a => Q)).comp E.subtype).polarBilin))⁻¹ := by
  have hp : ((QuadraticMap.pi (fun _ : Fin a => completedForm Q d)).comp E.subtype).polarBilin =
      ((QuadraticMap.pi (fun _ : Fin a => Q)).comp E.subtype).polarBilin := by
    ext x y
    exact congrArg (fun B => B x.val y.val) (repeated_completed_polar Q d a)
  have h := quadratic_twist_dichotomy
    ((QuadraticMap.pi (fun _ : Fin a => completedForm Q d)).comp E.subtype) ψ hψ 1
  rw [hp] at h
  simpa only [QuadraticMap.comp_apply, QuadraticMap.pi_apply, completedForm_apply,
    AddChar.one_apply, mul_one, Submodule.subtype_apply] using h

end Mathproof.Problem18RepeatedQuadratic20260930
end

-- Module 49/1686: Mathproof.Meta.Problem18RestrictionRank20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RestrictionRank20260930
open Module Matrix
variable {K : Type*} [Field K]
variable {V W Z : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup Z] [Module K Z]

/-- Rank-nullity on a specified image, keeping the actual intersection loss. -/
theorem finrank_map_add_intersection (f : W →ₗ[K] Z) (U : Submodule K W) :
    finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict] at h
  let e : LinearMap.ker (f.domRestrict U) ≃ₗ[K] ↥(U ⊓ LinearMap.ker f) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq] at h
  exact h

theorem finrank_comp_add_intersection (f : W →ₗ[K] Z) (g : V →ₗ[K] W) :
    finrank K (LinearMap.range (f.comp g)) +
      finrank K ↥(LinearMap.range g ⊓ LinearMap.ker f) =
        finrank K (LinearMap.range g) := by
  rw [LinearMap.range_comp]
  exact finrank_map_add_intersection f (LinearMap.range g)

variable {n m : ℕ}

end Mathproof.Problem18RestrictionRank20260930
end

-- Module 50/1686: Mathproof.Meta.Problem18QuadraticRestriction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18QuadraticRestriction20260930
open Module LinearMap
open Mathproof.Problem18RestrictionRank20260930
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_range_flip (B : V →ₗ[K] W →ₗ[K] K) :
    finrank K (LinearMap.range B.flip) = finrank K (LinearMap.range B) := by
  have he : B.flip = B.dualMap.comp (Module.evalEquiv K W).toLinearMap := rfl
  rw [he, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range B

/-- The precise intersection loss for a quadratic polar form restricted to an
arbitrary subspace. No nondegeneracy or characteristic assumption is used. -/
theorem polar_restriction_rank_loss (Q : QuadraticForm K V) (E : Submodule K V) :
    finrank K (LinearMap.range Q.polarBilin) ≤
      finrank K (LinearMap.range (Q.comp E.subtype).polarBilin) +
        2 * finrank K ↥(LinearMap.range Q.polarBilin ⊓
          LinearMap.ker E.subtype.dualMap) := by
  let T := Q.polarBilin.comp E.subtype
  have ht : T.flip = E.subtype.dualMap.comp Q.polarBilin := by
    ext x y
    exact QuadraticMap.polar_comm Q _ _
  have hp : (Q.comp E.subtype).polarBilin = E.subtype.dualMap.comp T := by
    ext x y
    rfl
  have h₁ : finrank K (LinearMap.range (E.subtype.dualMap.comp Q.polarBilin)) +
      finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap) =
      finrank K (LinearMap.range Q.polarBilin) :=
    finrank_comp_add_intersection E.subtype.dualMap Q.polarBilin
  have h₂ : finrank K (LinearMap.range (E.subtype.dualMap.comp T)) +
      finrank K ↥(LinearMap.range T ⊓ LinearMap.ker E.subtype.dualMap) =
      finrank K (LinearMap.range T) :=
    finrank_comp_add_intersection E.subtype.dualMap T
  have hle : LinearMap.range T ≤ LinearMap.range Q.polarBilin :=
    LinearMap.range_comp_le_range _ _
  have hi : finrank K ↥(LinearMap.range T ⊓ LinearMap.ker E.subtype.dualMap) ≤
      finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap) :=
    Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker E.subtype.dualMap) hle)
  have hr : finrank K (LinearMap.range (E.subtype.dualMap.comp Q.polarBilin)) =
      finrank K (LinearMap.range T) := by
    rw [← ht]
    exact finrank_range_flip T
  rw [← hp] at h₂
  calc
    _ = finrank K (LinearMap.range (E.subtype.dualMap.comp Q.polarBilin)) +
        finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap) := h₁.symm
    _ = finrank K (LinearMap.range T) +
        finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap) := by rw [hr]
    _ = (finrank K (LinearMap.range (Q.comp E.subtype).polarBilin) +
        finrank K ↥(LinearMap.range T ⊓ LinearMap.ker E.subtype.dualMap)) +
        finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap) := by rw [h₂]
    _ ≤ (finrank K (LinearMap.range (Q.comp E.subtype).polarBilin) +
        finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap)) +
        finrank K ↥(LinearMap.range Q.polarBilin ⊓ LinearMap.ker E.subtype.dualMap) :=
      Nat.add_le_add_right (Nat.add_le_add_left hi _) _
    _ = _ := by omega

end Mathproof.Problem18QuadraticRestriction20260930
end

-- Module 51/1686: Mathproof.Meta.Problem18RepeatedMoment20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RepeatedMoment20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18RepeatedQuadratic20260930
open Mathproof.Problem18QuadraticRestriction20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {a n : ℕ}

/-- Full diagonal-family moment bound on any restricted repeated-block space.
The number of diagonal parameters is n, independently of the row count a. -/
theorem repeated_diagonal_moment_le (i₀ : Fin a)
    (Q : QuadraticForm K (Fin n → K)) (E : Submodule K (Fin a → Fin n → K))
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ d : Fin n → K,
      (‖(∑ x : E, ψ (∑ i, completion Q d (x.val i))) / (Fintype.card E : ℂ)‖^2)^m) ≤
      (Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin) +
        (a*n - Module.finrank K E)) *
      (((Fintype.card K : ℝ)^Module.finrank K (LinearMap.range
        ((QuadraticMap.pi (fun _ : Fin a => Q)).comp E.subtype).polarBilin))⁻¹)^m := by
  let A (d : Fin n → K) : ℝ :=
    ‖(∑ x : E, ψ (∑ i, completion Q d (x.val i))) / (Fintype.card E : ℂ)‖^2
  let c : ℝ := ((Fintype.card K : ℝ)^Module.finrank K (LinearMap.range
    ((QuadraticMap.pi (fun _ : Fin a => Q)).comp E.subtype).polarBilin))⁻¹
  have hd (d : Fin n → K) : A d = 0 ∨ A d = c :=
    repeated_diagonal_dichotomy Q E ψ hψ d
  have hs : (∑ d, (A d)^m) =
      ((Finset.univ.filter (fun d => A d ≠ 0)).card : ℝ) * c^m := by
    calc
      _ = ∑ d : Fin n → K, if A d ≠ 0 then c^m else 0 := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hz : A d = 0
        · simp [hz, (show m ≠ 0 by omega)]
        · rw [if_pos hz, (hd d).resolve_left hz]
      _ = _ := by simp [Finset.sum_ite]
  have hc : (Fintype.card E : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hfilter : Finset.univ.filter (fun d : Fin n → K => A d ≠ 0) =
      Finset.univ.filter (fun d : Fin n → K =>
        (∑ x : E, ψ (∑ i, completion Q d (x.val i))) ≠ 0) := by
    ext d
    simp [A, hc]
  have hb := repeated_diagonal_support_le i₀ Q E ψ hψ
  have hbR : ((Finset.univ.filter (fun d : Fin n → K => A d ≠ 0)).card : ℝ) ≤
      (Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin) +
        (a*n - Module.finrank K E)) := by
    rw [hfilter]
    exact_mod_cast hb
  change (∑ d, (A d)^m) ≤ _
  rw [hs]
  exact mul_le_mul_of_nonneg_right hbR (by dsimp [c]; positivity)

/-- The same bound expressed through the actual polar-image/annihilator
intersection, ready for averaging over random constraint matrices. -/
theorem repeated_diagonal_moment_le_intersection (i₀ : Fin a)
    (Q : QuadraticForm K (Fin n → K)) (E : Submodule K (Fin a → Fin n → K))
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ d : Fin n → K,
      (‖(∑ x : E, ψ (∑ i, completion Q d (x.val i))) / (Fintype.card E : ℂ)‖^2)^m) ≤
      (Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin) +
        (a*n - Module.finrank K E)) *
      (((Fintype.card K : ℝ)^(a * Module.finrank K (LinearMap.range Q.polarBilin) -
        2 * Module.finrank K ↥(LinearMap.range
          (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin ⊓
          LinearMap.ker E.subtype.dualMap)))⁻¹)^m := by
  apply (repeated_diagonal_moment_le i₀ Q E ψ hψ m hm).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀
  · exact_mod_cast Fintype.card_pos (α := K)
  · have hr := polar_restriction_rank_loss (QuadraticMap.pi (fun _ : Fin a => Q)) E
    rw [pi_polar_rank] at hr
    omega

end Mathproof.Problem18RepeatedMoment20260930
end

-- Module 52/1686: Mathproof.Meta.Problem18RandomConstraintMoment20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RandomConstraintMoment20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18RepeatedMoment20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {d : ℕ}

/-- The common kernel of an independent family of d actual linear constraints. -/
abbrev constraintKernel (g : (Fin d → K) →ₗ[K] Module.Dual K V) : Submodule K V :=
  LinearMap.ker g.flip

theorem constraintKernel_codim (g : (Fin d → K) →ₗ[K] Module.Dual K V)
    (hg : Function.Injective g) :
    Module.finrank K V - Module.finrank K (constraintKernel g) = d := by
  have hs : Function.Surjective g.flip := LinearMap.flip_surjective_iff₁.mpr hg
  have hr := g.flip.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Subspace.dual_finrank_eq] at hr
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  change Module.finrank K V - Module.finrank K (LinearMap.ker g.flip) = d
  omega

/-- The annihilator of the common kernel is exactly the span of the constraints. -/
theorem constraintKernel_annihilator (g : (Fin d → K) →ₗ[K] Module.Dual K V) :
    LinearMap.ker (constraintKernel g).subtype.dualMap = LinearMap.range g := by
  change LinearMap.ker (LinearMap.ker g.flip).dualRestrict = _
  rw [Submodule.dualRestrict_ker_eq_dualAnnihilator,
    LinearMap.dualAnnihilator_ker_eq_range_flip]
  rfl

variable [Fintype K] [CharP K 2] {a n : ℕ}

/-- A moment bound on the genuine common kernel of independent constraints;
the only intersection parameter is between their span and the fixed polar image. -/
theorem diagonal_moment_on_constraint_kernel_le (i₀ : Fin a)
    (Q : QuadraticForm K (Fin n → K))
    (g : (Fin d → K) →ₗ[K] Module.Dual K (Fin a → Fin n → K))
    (hg : Function.Injective g) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ z : Fin n → K,
      (‖(∑ x : constraintKernel g, ψ (∑ i, completion Q z (x.val i))) /
        (Fintype.card (constraintKernel g) : ℂ)‖^2)^m) ≤
      (Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin) + d) *
        (((Fintype.card K : ℝ)^(a * Module.finrank K (LinearMap.range Q.polarBilin) -
          2 * Module.finrank K ↥(LinearMap.range g ⊓ LinearMap.range
            (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin)))⁻¹)^m := by
  have h := repeated_diagonal_moment_le_intersection i₀ Q (constraintKernel g) ψ hψ m hm
  have hc := constraintKernel_codim g hg
  simp only [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one] at hc
  rw [hc, constraintKernel_annihilator, inf_comm] at h
  exact h

end Mathproof.Problem18RandomConstraintMoment20260930
end

-- Module 53/1686: Mathproof.Meta.Problem18ConstraintSampleBridge20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ConstraintSampleBridge20260930

open scoped Matrix BigOperators
open Classical
open Mathproof.Problem18PureDiagonalAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930

variable {K : Type*} [Field K] [Fintype K]

/-- A flat coefficient vector represents a functional on curried arrays by dot product. -/
noncomputable def flatCoefficientsToDual (a b : ℕ) :
    (Fin a × Fin b → K) ≃ₗ[K] Module.Dual K (Fin a → Fin b → K) :=
  (dotProductEquiv K (Fin a × Fin b)).trans
    (LinearEquiv.dualMap (LinearEquiv.curry K K (Fin a) (Fin b))).symm

/-- Rows of a constraint matrix, combined by a vector, as independent linear
functionals on the curried array space. -/
noncomputable def constraintMapEquiv (a b d : ℕ) :
    Matrix (Fin d) (Fin a × Fin b) K ≃ₗ[K]
      ((Fin d → K) →ₗ[K] Module.Dual K (Fin a → Fin b → K)) :=
  Matrix.transposeLinearEquiv (Fin d) (Fin a × Fin b) K K ≪≫ₗ
    Matrix.toLin' ≪≫ₗ
      ((LinearEquiv.refl K (Fin d → K)).arrowCongr
        (flatCoefficientsToDual (K := K) a b))

theorem constraintMapEquiv_injective_iff_rank (a b d : ℕ)
    (M : Matrix (Fin d) (Fin a × Fin b) K) :
    Function.Injective (constraintMapEquiv (K := K) a b d M) ↔ M.rank = d := by
  have he : Function.Injective (constraintMapEquiv (K := K) a b d M) ↔
      Function.Injective M.transpose.mulVecLin := by
    constructor
    · intro h v w hvw
      apply h
      exact congrArg (flatCoefficientsToDual (K := K) a b) hvw
    · intro h v w hvw
      apply h
      apply (flatCoefficientsToDual (K := K) a b).injective
      exact hvw
  rw [he]
  constructor
  · intro hi
    have hk : LinearMap.ker M.transpose.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hi
    have hr := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [hk, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    rw [← Matrix.rank_transpose M, Matrix.rank]
    exact hr
  · intro hr
    have hr' : Module.finrank K (LinearMap.range M.transpose.mulVecLin) = d := by
      rw [← Matrix.rank, Matrix.rank_transpose, hr]
    have hdim := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [hr', Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    apply LinearMap.ker_eq_bot.mp
    rw [← Submodule.finrank_eq_zero]
    omega

/-- Uniform full-row-rank matrices and uniform injective dual maps are the same
finite sample, via row combination and dot-product duality. -/
noncomputable def constraintSampleEquiv (a b d : ℕ) :
    ConstraintSample K d (Fin a × Fin b) ≃
      {g : (Fin d → K) →ₗ[K] Module.Dual K (Fin a → Fin b → K) //
        Function.Injective g} :=
  Equiv.subtypeEquiv (constraintMapEquiv (K := K) a b d).toEquiv
    (fun M => (constraintMapEquiv_injective_iff_rank a b d M).symm)

theorem constraintMapEquiv_flip_curry (a b d : ℕ)
    (M : Matrix (Fin d) (Fin a × Fin b) K) (x : Fin a × Fin b → K) :
    (constraintMapEquiv (K := K) a b d M).flip
        (LinearEquiv.curry K K (Fin a) (Fin b) x) =
      dotProductEquiv K (Fin d) (M *ᵥ x) := by
  apply LinearMap.ext
  intro v
  change (M.transpose *ᵥ v) ⬝ᵥ x = (M *ᵥ x) ⬝ᵥ v
  calc
    (M.transpose *ᵥ v) ⬝ᵥ x = x ⬝ᵥ (M.transpose *ᵥ v) := dotProduct_comm _ _
    _ = v ⬝ᵥ (M *ᵥ x) := Matrix.dotProduct_transpose_mulVec _ _ _
    _ = (M *ᵥ x) ⬝ᵥ v := dotProduct_comm _ _

theorem mem_constraintKernel_constraintMapEquiv_iff (a b d : ℕ)
    (M : Matrix (Fin d) (Fin a × Fin b) K) (x : Fin a × Fin b → K) :
    LinearEquiv.curry K K (Fin a) (Fin b) x ∈
        constraintKernel (constraintMapEquiv (K := K) a b d M) ↔
      x ∈ LinearMap.ker M.mulVecLin := by
  change (constraintMapEquiv (K := K) a b d M).flip
      (LinearEquiv.curry K K (Fin a) (Fin b) x) = 0 ↔ M.mulVecLin x = 0
  rw [constraintMapEquiv_flip_curry]
  exact (dotProductEquiv K (Fin d)).map_eq_zero_iff

/-- Currying restricts to an equivalence between the matrix kernel and the
common kernel of the associated dual constraints. -/
noncomputable def constraintKernelEquiv (a b d : ℕ)
    (M : Matrix (Fin d) (Fin a × Fin b) K) :
    LinearMap.ker M.mulVecLin ≃ₗ[K]
      constraintKernel (constraintMapEquiv (K := K) a b d M) where
  toFun x := ⟨LinearEquiv.curry K K (Fin a) (Fin b) x,
    (mem_constraintKernel_constraintMapEquiv_iff a b d M x).2 x.property⟩
  invFun x := ⟨(LinearEquiv.curry K K (Fin a) (Fin b)).symm x,
    (mem_constraintKernel_constraintMapEquiv_iff a b d M _).1 (by
      simpa using x.property)⟩
  left_inv x := by
    apply Subtype.ext
    exact (LinearEquiv.curry K K (Fin a) (Fin b)).left_inv x
  right_inv x := by
    apply Subtype.ext
    exact (LinearEquiv.curry K K (Fin a) (Fin b)).right_inv x
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

end Mathproof.Problem18ConstraintSampleBridge20260930
end

-- Module 54/1686: Mathproof.Meta.Problem18CrossConstraint20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact finite-field count for independent rows subject to a matrix
constraint of rank s. This is the conditional q^(-s*z) factor in the
cross-orthogonality estimate for low-rank Gram anchors. -/

namespace Mathproof.Problem18CrossConstraint20260929

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (r k z s : ℕ) (L : (Fin r → F) →ₗ[F] (Fin k → F))

private def zeroRowsEquiv :
    {N : Fin z → Fin r → F // ∀ i, L (N i) = 0} ≃
      (Fin z → LinearMap.ker L) where
  toFun N i := ⟨N.1 i, by simpa only [LinearMap.mem_ker] using N.2 i⟩
  invFun K := ⟨fun i => K i, fun i => by
    simpa only [LinearMap.mem_ker] using (K i).property⟩
  left_inv N := by
    apply Subtype.ext
    funext i
    rfl
  right_inv K := by
    funext i
    apply Subtype.ext
    rfl

/-- Exact number of independent rows annihilated by a rank-s
linear constraint on r-coordinate rows. -/
theorem zeroRows_card (hRank : Module.finrank F (LinearMap.range L) = s) :
    Fintype.card {N : Fin z → Fin r → F // ∀ i, L (N i) = 0} =
      Fintype.card F ^ ((r - s) * z) := by
  classical
  have hdim : Module.finrank F (LinearMap.ker L) = r - s := by
    have h := L.finrank_range_add_finrank_ker
    rw [hRank] at h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  calc
    _ = Fintype.card (Fin z → LinearMap.ker L) :=
      Fintype.card_congr (zeroRowsEquiv r k z L)
    _ = Fintype.card (LinearMap.ker L) ^ z := by simp
    _ = Fintype.card F ^ ((r - s) * z) := by
      rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L), hdim, pow_mul]

/-- The exact finite counting identity behind the conditional probability
q^(-s*z). The sample space consists of all z independent F-valued rows. -/
theorem zeroRows_card_mul (hRank : Module.finrank F (LinearMap.range L) = s) :
    Fintype.card {N : Fin z → Fin r → F // ∀ i, L (N i) = 0} *
      Fintype.card F ^ (s * z) =
      Fintype.card (Fin z → Fin r → F) := by
  rw [zeroRows_card r k z s L hRank, ← pow_add]
  have hdim : s ≤ r := by
    have h := L.finrank_range_add_finrank_ker
    rw [hRank] at h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hexp : (r - s) * z + s * z = r * z := by
    rw [← add_mul, Nat.sub_add_cancel hdim]
  rw [hexp]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]

/-- Applied directly to a rank-s matrix: exactly a q^(-s*z) fraction
of z independent rows is orthogonal to all of its rows. -/
theorem matrixCrossConstraint_card_mul
    (A : Matrix (Fin k) (Fin r) F) (hRank : A.rank = s) :
    Fintype.card {N : Fin z → Fin r → F // ∀ i, A.mulVec (N i) = 0} *
      Fintype.card F ^ (s * z) =
      Fintype.card (Fin z → Fin r → F) := by
  have h : Module.finrank F (LinearMap.range A.mulVecLin) = s := by
    simpa only [Matrix.rank] using hRank
  change Fintype.card {N : Fin z → Fin r → F // ∀ i, A.mulVecLin (N i) = 0} *
    Fintype.card F ^ (s * z) = Fintype.card (Fin z → Fin r → F)
  exact zeroRows_card_mul r k z s A.mulVecLin h
end Mathproof.Problem18CrossConstraint20260929
end

-- Module 55/1686: Mathproof.Meta.Problem18IntersectionTail20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact finite-field random-annihilator intersection tail, before conditioning
on full row rank. -/

namespace Mathproof.Problem18IntersectionTail20260929

open Finset
open Mathproof.Problem18CrossConstraint20260929
open Mathproof.Problem18Grassmann20260929

variable {K : Type*} [Field K] [Fintype K]

private noncomputable def subspaceBasis {d u : ℕ}
    (U : {W : Submodule K (Fin d → K) // Module.finrank K W = u}) :
    Module.Basis (Fin u) K U.val :=
  Module.finBasisOfFinrankEq K U.val U.property

private noncomputable def basisMatrix {d u : ℕ}
    (U : {W : Submodule K (Fin d → K) // Module.finrank K W = u}) :
    Matrix (Fin u) (Fin d) K :=
  fun i j => ((subspaceBasis U i : U.val) : Fin d → K) j

private theorem basisMatrix_rank {d u : ℕ}
    (U : {W : Submodule K (Fin d → K) // Module.finrank K W = u}) :
    (basisMatrix U).rank = u := by
  have h : LinearIndependent K (fun i => ((subspaceBasis U i : U.val) : Fin d → K)) :=
    (subspaceBasis U).linearIndependent.map' U.val.subtype (Submodule.ker_subtype U.val)
  have h' : LinearIndependent K (basisMatrix U).row := by
    convert h using 1
    funext i j
    rfl
  simpa using h'.rank_matrix

private theorem basisMatrix_cross_zero {d u w : ℕ}
    (U : {W : Submodule K (Fin d → K) // Module.finrank K W = u})
    (N : Matrix (Fin w) (Fin d) K)
    (h : ∀ x : Fin d → K, x ∈ U.val → ∀ j : Fin w,
      ∑ i : Fin d, x i * N j i = 0) :
    ∀ j : Fin w, (basisMatrix U).mulVec (N j) = 0 := by
  intro j
  funext i
  have hi := h ((subspaceBasis U i : U.val) : Fin d → K)
    (subspaceBasis U i).property j
  simpa [basisMatrix, Matrix.mulVec, dotProduct] using hi

/-- The probability that the row-annihilator of a uniform w-by-d matrix contains
some u-dimensional subspace is bounded uniformly over all finite fields. -/
theorem random_annihilator_intersection_tail (d u w : ℕ) (hu : u ≤ d) :
    (Nat.card {N : Matrix (Fin w) (Fin d) K //
      ∃ U : {W : Submodule K (Fin d → K) // Module.finrank K W = u},
        ∀ x : Fin d → K, x ∈ U.val → ∀ j : Fin w,
          ∑ i : Fin d, x i * N j i = 0} : ℝ) /
      Fintype.card (Fin w → Fin d → K) ≤
        4 * (Fintype.card K : ℝ) ^ (u * (d - u)) *
          ((Fintype.card K : ℝ) ^ (u * w))⁻¹ := by
  classical
  let S := {W : Submodule K (Fin d → K) // Module.finrank K W = u}
  let T := Finset.univ.filter (fun N : Matrix (Fin w) (Fin d) K =>
    ∃ U : S, ∀ x : Fin d → K, x ∈ U.val → ∀ j : Fin w,
      ∑ i : Fin d, x i * N j i = 0)
  let E : S → Finset (Matrix (Fin w) (Fin d) K) :=
    fun U => Finset.univ.filter (fun N => ∀ j : Fin w, (basisMatrix U).mulVec (N j) = 0)
  have hcover : T ⊆ (Finset.univ : Finset S).biUnion E := by
    intro N hN
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    obtain ⟨U, hU⟩ := hN
    apply Finset.mem_biUnion.mpr
    exact ⟨U, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, basisMatrix_cross_zero U N hU⟩⟩
  have hcard : (T.card : ℝ) ≤ ∑ U : S, ((E U).card : ℝ) := by
    have h' : (T.card : ℝ) ≤ ((∑ U : S, (E U).card : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le)
    simpa only [Nat.cast_sum] using h'
  have hprob (U : S) :
      ((E U).card : ℝ) / Fintype.card (Fin w → Fin d → K) =
        ((Fintype.card K : ℝ) ^ (u * w))⁻¹ := by
    have hc := matrixCrossConstraint_card_mul (F := K) d u w u
      (basisMatrix U) (basisMatrix_rank U)
    have hEcard : (E U).card = Fintype.card
        {N : Fin w → Fin d → K // ∀ j : Fin w, (basisMatrix U).mulVec (N j) = 0} := by
      rw [← Fintype.card_coe (E U)]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro N
      simp [E]
    have hcNat : (E U).card * Fintype.card K ^ (u * w) =
        Fintype.card (Fin w → Fin d → K) := by
      rw [hEcard]
      exact hc
    have hc' : ((E U).card : ℝ) * (Fintype.card K : ℝ) ^ (u * w) =
        Fintype.card (Fin w → Fin d → K) := by
      exact_mod_cast hcNat
    have ht : (0 : ℝ) < Fintype.card (Fin w → Fin d → K) := by positivity
    have hE : ((E U).card : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hc'
      exact (ne_of_gt ht) hc'.symm
    rw [← hc']
    field_simp
  have hS := subspace_card_bound (K := K) d u hu
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (T.card : ℝ) / Fintype.card (Fin w → Fin d → K) ≤ _
  calc
    _ ≤ (∑ U : S, ((E U).card : ℝ)) /
        Fintype.card (Fin w → Fin d → K) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ U : S, (((E U).card : ℝ) /
        Fintype.card (Fin w → Fin d → K)) := by rw [Finset.sum_div]
    _ = ∑ _U : S, ((Fintype.card K : ℝ) ^ (u * w))⁻¹ := by
      apply Finset.sum_congr rfl
      intro U _
      exact hprob U
    _ = (Nat.card S : ℝ) * ((Fintype.card K : ℝ) ^ (u * w))⁻¹ := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right hS (by positivity)

end Mathproof.Problem18IntersectionTail20260929
end

-- Module 56/1686: Mathproof.Meta.Problem18ConditionedTail20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Conditioning the independently audited random-annihilator tail on any
positive-density source event. This uses only event inclusion, never
independence between the event and the annihilator. -/

namespace Mathproof.Problem18ConditionedTail20260929

private theorem finite_conditioned_event_bound
    {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) (R : ℝ)
    (hΩ : 0 < (Nat.card Ω : ℝ)) (hR : 0 ≤ R)
    (hP : (Nat.card {x : Ω // P x} : ℝ) / Nat.card Ω ≤ R)
    (hQ : (1 / 4 : ℝ) ≤
      (Nat.card {x : Ω // Q x} : ℝ) / Nat.card Ω) :
    (Nat.card {x : Ω // P x ∧ Q x} : ℝ) /
      Nat.card {x : Ω // Q x} ≤ 4 * R := by
  have hIQ : Nat.card {x : Ω // P x ∧ Q x} ≤
      Nat.card {x : Ω // P x} := by
    apply Nat.card_le_card_of_injective
      (fun x : {x : Ω // P x ∧ Q x} => (⟨x.1, x.2.1⟩ : {x : Ω // P x}))
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {x : Ω // P x} => z.val) h
  have hIQ' : (Nat.card {x : Ω // P x ∧ Q x} : ℝ) ≤
      Nat.card {x : Ω // P x} := by exact_mod_cast hIQ
  have hQmass : (Nat.card Ω : ℝ) ≤
      4 * (Nat.card {x : Ω // Q x} : ℝ) := by
    have hh := (le_div_iff₀ hΩ).mp hQ
    nlinarith
  have hQpos : (0 : ℝ) < Nat.card {x : Ω // Q x} := by
    nlinarith
  have hPmass : (Nat.card {x : Ω // P x} : ℝ) ≤ R * Nat.card Ω :=
    (div_le_iff₀ hΩ).mp hP
  apply (div_le_iff₀ hQpos).mpr
  calc
    (Nat.card {x : Ω // P x ∧ Q x} : ℝ) ≤
        Nat.card {x : Ω // P x} := hIQ'
    _ ≤ R * Nat.card Ω := hPmass
    _ ≤ R * (4 * (Nat.card {x : Ω // Q x} : ℝ)) :=
      mul_le_mul_of_nonneg_left hQmass hR
    _ = (4 * R) * Nat.card {x : Ω // Q x} := by ring

def ambientEquiv {K : Type*} [Field K] (d w t : ℕ) :
    (Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K) ≃
      Matrix (Fin d) (Fin (w + t)) K :=
  ((Equiv.sumArrowEquivProdArrow (Fin w) (Fin t) (Fin d → K)).symm.trans
    (Equiv.piCongrLeft (fun _ : Fin (w + t) => Fin d → K)
      (finSumFinEquiv : Fin w ⊕ Fin t ≃ Fin (w + t)))).trans
    (Matrix.transposeAddEquiv _ _ _).toEquiv

/-- For an ambient `d × (w+t)` matrix conditioned to have full row rank,
the first `w` columns annihilate some `u`-plane with probability at most
`16 q^{u(d-u)-uw}`. The ambient matrix is represented as its two independent
uniform blocks. The full-rank and annihilator events are *not* assumed
independent. -/
theorem conditional_annihilator_tail_ambient_full_row_rank
    {K : Type*} [Field K] [Fintype K]
    (d u w t : ℕ) (hu : u ≤ d) (hd : d ≤ w + t) :
    (Nat.card {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
      (∃ U : {W : Submodule K (Fin d → K) // Module.finrank K W = u},
        ∀ x : Fin d → K, x ∈ U.val → ∀ j : Fin w,
          ∑ i : Fin d, x i * z.1 j i = 0) ∧
      (ambientEquiv d w t z).rank = d} : ℝ) /
      Nat.card {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
        (ambientEquiv d w t z).rank = d} ≤
      16 * (Fintype.card K : ℝ) ^ (u * (d - u)) *
        ((Fintype.card K : ℝ) ^ (u * w))⁻¹ := by
  let A := Matrix (Fin w) (Fin d) K
  let B := Matrix (Fin t) (Fin d) K
  let Ω := A × B
  let E : A → Prop := fun N =>
    ∃ U : {W : Submodule K (Fin d → K) // Module.finrank K W = u},
      ∀ x : Fin d → K, x ∈ U.val → ∀ j : Fin w,
        ∑ i : Fin d, x i * N j i = 0
  let P : Ω → Prop := fun z => E z.1
  let Q : Ω → Prop := fun z => (ambientEquiv d w t z).rank = d
  let R : ℝ := 4 * (Fintype.card K : ℝ) ^ (u * (d - u)) *
    ((Fintype.card K : ℝ) ^ (u * w))⁻¹
  have hA : (0 : ℝ) < Nat.card A := by
    dsimp [A]
    rw [Nat.card_eq_fintype_card]
    positivity
  have hB : (0 : ℝ) < Nat.card B := by
    dsimp [B]
    rw [Nat.card_eq_fintype_card]
    positivity
  have hΩ : (0 : ℝ) < Nat.card Ω := by
    rw [show Nat.card Ω = Nat.card A * Nat.card B by simp [Ω]]
    simpa only [Nat.cast_mul] using mul_pos hA hB
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let eFirst : {z : Ω // P z} ≃ {N : A // E N} × B :=
    { toFun := fun z => (⟨z.1.1, z.2⟩, z.1.2)
      invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
      left_inv := by intro z; cases z; rfl
      right_inv := by intro z; cases z with | mk a b => cases a; rfl }
  have hEcard : Nat.card {z : Ω // P z} =
      Nat.card {N : A // E N} * Nat.card B := by
    calc
      _ = Nat.card ({N : A // E N} × B) := Nat.card_congr eFirst
      _ = _ := by simp only [Nat.card_prod]
  have hΩcard : Nat.card Ω = Nat.card A * Nat.card B := by
    simp only [Ω, Nat.card_prod]
  have hEraw : (Nat.card {N : A // E N} : ℝ) / Nat.card A ≤ R := by
    simpa only [A, E, R, Matrix, Nat.card_eq_fintype_card] using
      (Mathproof.Problem18IntersectionTail20260929.random_annihilator_intersection_tail
        (K := K) d u w hu)
  have hEjoint : (Nat.card {z : Ω // P z} : ℝ) / Nat.card Ω ≤ R := by
    apply (div_le_iff₀ hΩ).mpr
    have hEraw' := (div_le_iff₀ hA).mp hEraw
    have hmult := mul_le_mul_of_nonneg_right hEraw' hB.le
    rw [hEcard, hΩcard]
    simpa only [Nat.cast_mul, mul_assoc] using hmult
  have hQcard : Nat.card {z : Ω // Q z} =
      Nat.card {M : Matrix (Fin d) (Fin (w + t)) K // M.rank = d} := by
    change Nat.card {z : A × B // (ambientEquiv d w t z).rank = d} = _
    exact Nat.card_congr (Equiv.subtypeEquivOfSubtype
      (p := fun M : Matrix (Fin d) (Fin (w + t)) K => M.rank = d)
      (ambientEquiv d w t))
  have hQmass : (1 / 4 : ℝ) ≤
      (Nat.card {z : Ω // Q z} : ℝ) / Nat.card Ω := by
    rw [hQcard]
    have he : Nat.card Ω = Nat.card (Matrix (Fin d) (Fin (w + t)) K) :=
      Nat.card_congr (ambientEquiv d w t)
    rw [he]
    exact Mathproof.Problem18RankDensity20260929.fullRowRank_density_ge_quarter
      (K := K) hd
  have hb := finite_conditioned_event_bound P Q R hΩ hR hEjoint hQmass
  change _ ≤ 16 * (Fintype.card K : ℝ) ^ (u * (d - u)) *
    ((Fintype.card K : ℝ) ^ (u * w))⁻¹
  dsimp [R] at hb
  nlinarith [hb]
end Mathproof.Problem18ConditionedTail20260929
end

-- Module 57/1686: Mathproof.Meta.Problem18KernelTail20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18KernelTail20260930
open scoped BigOperators Matrix
open Matrix Module
variable {K : Type*} [Field K] [Fintype K]

theorem exists_subspace_of_dimension_le {d u : ℕ}
    (W : Submodule K (Fin d → K)) (hu : u ≤ finrank K W) :
    ∃ U : Submodule K (Fin d → K), U ≤ W ∧ finrank K U = u := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hu
  let g : Fin u → (Fin d → K) := fun j => (f j).val
  have hg : LinearIndependent K g := hf.map' W.subtype W.ker_subtype
  refine ⟨Submodule.span K (Set.range g), ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact (f j).property
  · simpa using finrank_span_eq_card hg

theorem annihilator_event_iff_rank {d u w : ℕ} (N : Matrix (Fin w) (Fin d) K) :
    (∃ U : {W : Submodule K (Fin d → K) // finrank K W = u},
      ∀ x : Fin d → K, x ∈ U.val → ∀ j : Fin w,
        ∑ i : Fin d, x i * N j i = 0) ↔ N.rank + u ≤ d := by
  have hdim := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  change N.rank + _ = _ at hdim
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  constructor
  · rintro ⟨U, hU⟩
    have hle : U.val ≤ LinearMap.ker N.mulVecLin := by
      intro x hx
      change N *ᵥ x = 0
      ext j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hU x hx j
    have hi := Submodule.finrank_mono hle
    rw [U.property] at hi
    omega
  · intro h
    obtain ⟨U, hU, hd⟩ := exists_subspace_of_dimension_le (LinearMap.ker N.mulVecLin)
      (show u ≤ finrank K (LinearMap.ker N.mulVecLin) by omega)
    refine ⟨⟨U, hd⟩, ?_⟩
    intro x hx j
    have hz : N *ᵥ x = 0 := hU hx
    have hj := congrFun hz j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

/-- The conditioned counting theorem as an explicit rank-deficiency event. -/
theorem conditional_projection_rank_tail
    (d u w t : ℕ) (hu : u ≤ d) (hd : d ≤ w + t) :
    (Nat.card {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
      z.1.rank + u ≤ d ∧
      (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d} : ℝ) /
      Nat.card {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
        (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d} ≤
      16 * (Fintype.card K : ℝ) ^ (u * (d-u)) *
        ((Fintype.card K : ℝ) ^ (u*w))⁻¹ := by
  have h := Mathproof.Problem18ConditionedTail20260929.conditional_annihilator_tail_ambient_full_row_rank (K := K) d u w t hu hd
  simp_rw [annihilator_event_iff_rank] at h
  exact h

end Mathproof.Problem18KernelTail20260930
end

-- Module 58/1686: Mathproof.Meta.Problem18IntersectionGeometry20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IntersectionGeometry20260930
open scoped BigOperators Matrix
open Module Matrix
variable {K : Type*} [Field K]

theorem intersection_range_finrank_eq_ker_comp
    {V W Z : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (f : W →ₗ[K] Z) (g : V →ₗ[K] W) (hg : Function.Injective g) :
    finrank K ↥(LinearMap.range g ⊓ LinearMap.ker f) =
      finrank K (LinearMap.ker (f.comp g)) := by
  let L : LinearMap.ker (f.comp g) →ₗ[K]
      ↥(LinearMap.range g ⊓ LinearMap.ker f) :=
    { toFun := fun x => ⟨g x.val, ⟨x.val, rfl⟩, x.property⟩
      map_add' := by intros; apply Subtype.ext; exact g.map_add _ _
      map_smul' := by intros; apply Subtype.ext; exact g.map_smul _ _ }
  have hi : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply hg
    exact congrArg Subtype.val h
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := y.property.1
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change f (g x) = 0
      rw [hx]
      exact y.property.2
    · apply Subtype.ext
      exact hx
  exact (LinearEquiv.ofBijective L ⟨hi, hs⟩).finrank_eq.symm

def blockMap {d w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K) :
    (Fin d → K) →ₗ[K] ((Fin w → K) × (Fin t → K)) :=
  z.1.mulVecLin.prod z.2.mulVecLin

theorem block_intersection_finrank {d w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K)
    (hz : Function.Injective (blockMap z)) :
    finrank K ↥(LinearMap.range (blockMap z) ⊓
      LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K))) =
        finrank K (LinearMap.ker z.1.mulVecLin) := by
  have he : (LinearMap.fst K (Fin w → K) (Fin t → K)).comp (blockMap z) =
      z.1.mulVecLin := by ext x j; rfl
  have h := intersection_range_finrank_eq_ker_comp
    (LinearMap.fst K (Fin w → K) (Fin t → K)) (blockMap z) hz
  rw [he] at h
  exact h

theorem ambient_mulVec_first {d w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K)
    (x : Fin d → K) (j : Fin w) :
    ((Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z)ᵀ *ᵥ x)
      (finSumFinEquiv (Sum.inl j)) = (z.1 *ᵥ x) j := by
  change ((Equiv.piCongrLeft (fun _ : Fin (w+t) => Fin d → K) finSumFinEquiv)
    ((Equiv.sumArrowEquivProdArrow (Fin w) (Fin t) (Fin d → K)).symm z)
    (finSumFinEquiv (Sum.inl j))) ⬝ᵥ x = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem ambient_mulVec_second {d w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K)
    (x : Fin d → K) (j : Fin t) :
    ((Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z)ᵀ *ᵥ x)
      (finSumFinEquiv (Sum.inr j)) = (z.2 *ᵥ x) j := by
  change ((Equiv.piCongrLeft (fun _ : Fin (w+t) => Fin d → K) finSumFinEquiv)
    ((Equiv.sumArrowEquivProdArrow (Fin w) (Fin t) (Fin d → K)).symm z)
    (finSumFinEquiv (Sum.inr j))) ⬝ᵥ x = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem blockMap_injective_of_full_rank {d w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K)
    (hz : (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d) :
    Function.Injective (blockMap z) := by
  let B := Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z
  have hi : Function.Injective Bᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hd := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    change Bᵀ.rank + _ = _ at hd
    rw [Matrix.rank_transpose] at hd
    change B.rank = d at hz
    rw [hz] at hd
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    omega
  intro x y h
  apply hi
  ext j
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
  cases k with
  | inl j =>
    change (Bᵀ *ᵥ x) (finSumFinEquiv (Sum.inl j)) =
      (Bᵀ *ᵥ y) (finSumFinEquiv (Sum.inl j))
    rw [ambient_mulVec_first, ambient_mulVec_first]
    exact congrArg (fun v : (Fin w → K) × (Fin t → K) => v.1 j) h
  | inr j =>
    change (Bᵀ *ᵥ x) (finSumFinEquiv (Sum.inr j)) =
      (Bᵀ *ᵥ y) (finSumFinEquiv (Sum.inr j))
    rw [ambient_mulVec_second, ambient_mulVec_second]
    exact congrArg (fun v : (Fin w → K) × (Fin t → K) => v.2 j) h

theorem block_intersection_event_iff {d u w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K)
    (hz : (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d) :
    (u ≤ finrank K ↥(LinearMap.range (blockMap z) ⊓
      LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K)))) ↔
        z.1.rank + u ≤ d := by
  rw [block_intersection_finrank z (blockMap_injective_of_full_rank z hz)]
  have h := LinearMap.finrank_range_add_finrank_ker z.1.mulVecLin
  change z.1.rank + _ = _ at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- Actual subspace intersection tail for uniform full-rank ambient samples,
in coordinates adapted to a fixed t-dimensional subspace. -/
theorem conditional_block_intersection_tail [Fintype K]
    (d u w t : ℕ) (hu : u ≤ d) (hd : d ≤ w+t) :
    (Nat.card {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
      (u ≤ finrank K ↥(LinearMap.range (blockMap z) ⊓
        LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K)))) ∧
      (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d} : ℝ) /
      Nat.card {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
        (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d} ≤
      16 * (Fintype.card K : ℝ) ^ (u * (d-u)) *
        ((Fintype.card K : ℝ) ^ (u*w))⁻¹ := by
  have he :
      {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
        (u ≤ finrank K ↥(LinearMap.range (blockMap z) ⊓
          LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K)))) ∧
        (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d} ≃
      {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
        z.1.rank + u ≤ d ∧
        (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d} :=
    Equiv.subtypeEquivRight (fun z => by
      constructor
      · intro h
        exact ⟨(block_intersection_event_iff z h.2).mp h.1, h.2⟩
      · intro h
        exact ⟨(block_intersection_event_iff z h.2).mpr h.1, h.2⟩)
  rw [Nat.card_congr he]
  exact Mathproof.Problem18KernelTail20260930.conditional_projection_rank_tail d u w t hu hd

end Mathproof.Problem18IntersectionGeometry20260930
end

-- Module 59/1686: Mathproof.Meta.Problem18IntersectionMoment20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IntersectionMoment20260930
open scoped BigOperators Matrix
open Module Matrix
open Mathproof.Problem18IntersectionGeometry20260930
variable {K : Type*} [Field K] [Fintype K]

abbrev FullRankSample (d w t : ℕ) :=
  {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
    (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d}

noncomputable def intersectionDimension {d w t : ℕ} (z : FullRankSample (K := K) d w t) :=
  finrank K ↥(LinearMap.range (blockMap z.val) ⊓
    LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K)))

theorem intersectionDimension_le {d w t : ℕ} (z : FullRankSample (K := K) d w t) :
    intersectionDimension z ≤ d := by
  unfold intersectionDimension
  rw [block_intersection_finrank z.val (blockMap_injective_of_full_rank z.val z.property)]
  have h := LinearMap.finrank_range_add_finrank_ker z.val.1.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

open Classical in
/-- Average any nonnegative intersection weight over the actual full-rank
sample space. The intersection distribution is supplied by a proved count. -/
theorem intersection_weight_average_bound
    (d w t : ℕ) (hd : d ≤ w+t) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ z : FullRankSample (K := K) d w t, f (intersectionDimension z)) /
        Nat.card (FullRankSample (K := K) d w t) ≤
      ∑ u : Fin (d+1),
        (16 * (Fintype.card K : ℝ) ^ (u.val * (d-u.val)) *
          ((Fintype.card K : ℝ) ^ (u.val*w))⁻¹) * f u.val := by
  let Ω := FullRankSample (K := K) d w t
  let ix : Ω → Fin (d+1) :=
    fun z => ⟨intersectionDimension z, Nat.lt_succ_of_le (intersectionDimension_le z)⟩
  have hc (u : Fin (d+1)) :
      (Nat.card {z : Ω // ix z = u} : ℝ) / Nat.card Ω ≤
        16 * (Fintype.card K : ℝ) ^ (u.val * (d-u.val)) *
          ((Fintype.card K : ℝ) ^ (u.val*w))⁻¹ := by
    let T := {z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K //
      (u.val ≤ finrank K ↥(LinearMap.range (blockMap z) ⊓
        LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K)))) ∧
      (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d}
    let emb : {z : Ω // ix z = u} → T := fun z =>
      ⟨z.val.val, by
        constructor
        · have he := congrArg Fin.val z.property
          change intersectionDimension z.val = u.val at he
          exact he.ge
        · exact z.val.property⟩
    have hinj : Function.Injective emb := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      simpa only [emb] using congrArg (fun z : T => z.val) h
    have hn : (Nat.card {z : Ω // ix z = u} : ℝ) ≤ Nat.card T := by
      exact_mod_cast Nat.card_le_card_of_injective emb hinj
    exact (div_le_div_of_nonneg_right hn (by positivity)).trans
      (conditional_block_intersection_tail d u.val w t (Nat.le_of_lt_succ u.isLt) hd)
  have he := Fintype.sum_fiberwise' ix (fun u => f u.val)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at he
  change (∑ z : Ω, f (ix z).val) / Nat.card Ω ≤ _
  rw [← he, Finset.sum_div]
  apply Finset.sum_le_sum
  intro u _
  calc
    (Nat.card {z : Ω // ix z = u} : ℝ) * f u.val / Nat.card Ω =
        ((Nat.card {z : Ω // ix z = u} : ℝ) / Nat.card Ω) * f u.val := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc u) (hf u.val)

end Mathproof.Problem18IntersectionMoment20260930
end

-- Module 60/1686: Mathproof.Meta.Problem18AdaptedCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AdaptedCoordinates20260930
open scoped Matrix
open Module Matrix
open Mathproof.Problem18IntersectionGeometry20260930
open Mathproof.Problem18IntersectionMoment20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem exists_adaptedCoordinates (U : Submodule K V) :
    ∃ e : V ≃ₗ[K]
        ((Fin (finrank K V - finrank K U) → K) × (Fin (finrank K U) → K)),
      ∀ x, (e x).1 = 0 ↔ x ∈ U := by
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  have hsum := Submodule.finrank_add_eq_of_isCompl hUC
  have hC : finrank K C = finrank K V - finrank K U := by omega
  let bC := Module.finBasisOfFinrankEq K C hC
  let bU := Module.finBasisOfFinrankEq K U rfl
  let decomp : V ≃ₗ[K] C × U :=
    (Submodule.prodEquivOfIsCompl C U hUC.symm).symm
  let coords : (C × U) ≃ₗ[K]
      ((Fin (finrank K V - finrank K U) → K) ×
        (Fin (finrank K U) → K)) :=
    bC.equivFun.prodCongr bU.equivFun
  refine ⟨decomp.trans coords, ?_⟩
  intro x
  change bC.equivFun (decomp x).1 = 0 ↔ x ∈ U
  rw [bC.equivFun.map_eq_zero_iff]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero C U hUC.symm

/-- Coordinates on linear maps, expressed as the two block matrices used by
the intersection geometry modules. -/
noncomputable def coordinateMatrixEquiv {d w t : ℕ}
    (e : V ≃ₗ[K] ((Fin w → K) × (Fin t → K))) :
    ((Fin d → K) →ₗ[K] V) ≃ₗ[K]
      (Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K) :=
  ((LinearEquiv.refl K (Fin d → K)).arrowCongr e) ≪≫ₗ
    (LinearMap.prodEquiv K).symm ≪≫ₗ
      (LinearMap.toMatrix'.prodCongr LinearMap.toMatrix')

theorem blockMap_coordinateMatrixEquiv {d w t : ℕ}
    (e : V ≃ₗ[K] ((Fin w → K) × (Fin t → K)))
    (L : (Fin d → K) →ₗ[K] V) :
    blockMap (coordinateMatrixEquiv e L) = e.toLinearMap.comp L := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext i
    simp [coordinateMatrixEquiv, blockMap, LinearEquiv.arrowCongr_apply,
      LinearMap.toMatrix'_mulVec]
  · funext i
    simp [coordinateMatrixEquiv, blockMap, LinearEquiv.arrowCongr_apply,
      LinearMap.toMatrix'_mulVec]

theorem coordinateMatrixEquiv_injective_iff {d w t : ℕ}
    (e : V ≃ₗ[K] ((Fin w → K) × (Fin t → K)))
    (L : (Fin d → K) →ₗ[K] V) :
    Function.Injective (blockMap (coordinateMatrixEquiv e L)) ↔
      Function.Injective L := by
  rw [blockMap_coordinateMatrixEquiv]
  constructor
  · intro h x y hxy
    apply h
    simp only [LinearMap.comp_apply, hxy]
  · intro h x y hxy
    apply h
    apply e.injective
    exact hxy

theorem blockMap_injective_iff_ambient_rank {d w t : ℕ}
    (z : Matrix (Fin w) (Fin d) K × Matrix (Fin t) (Fin d) K) :
    Function.Injective (blockMap z) ↔
      (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z).rank = d := by
  constructor
  · intro hz
    let B := Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t z
    have hi : Function.Injective Bᵀ.mulVecLin := by
      intro x y hxy
      apply hz
      apply Prod.ext
      · ext j
        change (z.1 *ᵥ x) j = (z.1 *ᵥ y) j
        rw [← ambient_mulVec_first z x j, ← ambient_mulVec_first z y j]
        exact congrArg (fun v => v (finSumFinEquiv (Sum.inl j))) hxy
      · ext j
        change (z.2 *ᵥ x) j = (z.2 *ᵥ y) j
        rw [← ambient_mulVec_second z x j, ← ambient_mulVec_second z y j]
        exact congrArg (fun v => v (finSumFinEquiv (Sum.inr j))) hxy
    have hk : LinearMap.ker Bᵀ.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hi
    have hd := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    rw [hk, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    rw [← Matrix.rank_transpose B, Matrix.rank]
    exact hd
  · exact blockMap_injective_of_full_rank z

theorem coordinate_rank_iff_injective {d w t : ℕ}
    (e : V ≃ₗ[K] ((Fin w → K) × (Fin t → K)))
    (L : (Fin d → K) →ₗ[K] V) :
    (Mathproof.Problem18ConditionedTail20260929.ambientEquiv d w t
      (coordinateMatrixEquiv e L)).rank = d ↔ Function.Injective L := by
  rw [← blockMap_injective_iff_ambient_rank,
    coordinateMatrixEquiv_injective_iff]

theorem adapted_intersection_finrank_eq_ker_first {d w t : ℕ}
    (e : V ≃ₗ[K] ((Fin w → K) × (Fin t → K)))
    (L : (Fin d → K) →ₗ[K] V) (hL : Function.Injective L) :
    finrank K ↥(LinearMap.range L ⊓
      LinearMap.ker ((LinearMap.fst K (Fin w → K) (Fin t → K)).comp
        e.toLinearMap)) =
    finrank K (LinearMap.ker
      ((LinearMap.fst K (Fin w → K) (Fin t → K)).comp
        (e.toLinearMap.comp L))) := by
  exact intersection_range_finrank_eq_ker_comp
    ((LinearMap.fst K (Fin w → K) (Fin t → K)).comp e.toLinearMap) L hL

theorem adapted_intersection_finrank_eq_first_matrix_ker {d w t : ℕ}
    (e : V ≃ₗ[K] ((Fin w → K) × (Fin t → K)))
    (L : (Fin d → K) →ₗ[K] V) (hL : Function.Injective L) :
    finrank K ↥(LinearMap.range L ⊓
      LinearMap.ker ((LinearMap.fst K (Fin w → K) (Fin t → K)).comp
        e.toLinearMap)) =
    finrank K (LinearMap.ker (coordinateMatrixEquiv e L).1.mulVecLin) := by
  rw [adapted_intersection_finrank_eq_ker_first e L hL]
  have hb := blockMap_coordinateMatrixEquiv e L
  have hf := congrArg
    (fun F => (LinearMap.fst K (Fin w → K) (Fin t → K)).comp F) hb
  have hfirst :
      (coordinateMatrixEquiv e L).1.mulVecLin =
        (LinearMap.fst K (Fin w → K) (Fin t → K)).comp
          (e.toLinearMap.comp L) := by
    rw [← hf]
    rfl
  rw [← hfirst]

end Mathproof.Problem18AdaptedCoordinates20260930
end

-- Module 61/1686: Mathproof.Meta.Problem18InvariantIntersectionAverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18InvariantIntersectionAverage20260930
open scoped BigOperators
open Classical
attribute [local instance] Fintype.ofFinite
open Mathproof.Problem18AdaptedCoordinates20260930
open Mathproof.Problem18IntersectionGeometry20260930
open Mathproof.Problem18IntersectionMoment20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18RepeatedQuadratic20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V]

noncomputable local instance linearMapFintype
    {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] [Fintype U] [Fintype W] :
    Fintype (U →ₗ[K] W) :=
  Fintype.ofInjective (fun L : U →ₗ[K] W => (L : U → W)) DFunLike.coe_injective
abbrev InjectiveSample (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) :=
  {L : (Fin d → K) →ₗ[K] V // Function.Injective L}

/-- Coordinate-independent form of the proved intersection-distribution bound.
The sample consists of all injective maps with the uniform finite law. -/
theorem invariant_intersection_weight_average_le (U : Submodule K V) (d : ℕ)
    (hd : d ≤ Module.finrank K V) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ L : InjectiveSample K V d,
      f (Module.finrank K ↥(LinearMap.range L.val ⊓ U))) /
      Nat.card (InjectiveSample K V d) ≤
      ∑ u : Fin (d+1),
        (16 * (Fintype.card K : ℝ)^(u.val*(d-u.val)) *
          ((Fintype.card K : ℝ)^(u.val*(Module.finrank K V - Module.finrank K U)))⁻¹) * f u.val := by
  let w := Module.finrank K V - Module.finrank K U
  let t := Module.finrank K U
  obtain ⟨e, he⟩ := exists_adaptedCoordinates U
  let es : InjectiveSample K V d ≃ FullRankSample (K := K) d w t :=
    Equiv.subtypeEquiv (coordinateMatrixEquiv e).toEquiv
      (fun L => (coordinate_rank_iff_injective e L).symm)
  have hk : LinearMap.ker ((LinearMap.fst K (Fin w → K) (Fin t → K)).comp e.toLinearMap) = U := by
    ext x
    exact he x
  have hi (L : InjectiveSample K V d) :
      intersectionDimension (es L) = Module.finrank K ↥(LinearMap.range L.val ⊓ U) := by
    change Module.finrank K ↥(LinearMap.range (blockMap (coordinateMatrixEquiv e L.val)) ⊓
      LinearMap.ker (LinearMap.fst K (Fin w → K) (Fin t → K))) = _
    rw [block_intersection_finrank _
      ((coordinateMatrixEquiv_injective_iff e L.val).mpr L.property)]
    have h := adapted_intersection_finrank_eq_first_matrix_ker e L.val L.property
    rw [hk] at h
    exact h.symm
  have hdim := U.finrank_le
  have hd' : d ≤ w+t := by dsimp [w,t]; omega
  have h := intersection_weight_average_bound (K := K) d w t hd' f hf
  rw [← Equiv.sum_comp es] at h
  simp_rw [hi] at h
  rw [← Nat.card_congr es] at h
  exact h

variable [CharP K 2]

/-- Averaged restricted Fourier moment for the actual repeated-block quadratic
phase. Both the constraint sample and the intersection distribution are proved. -/
theorem averaged_repeated_diagonal_moment_le (a n d : ℕ) (i₀ : Fin a)
    (Q : QuadraticForm K (Fin n → K)) (hd : d ≤ a*n)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin n → K)) d,
      ∑ z : Fin n → K,
        (‖(∑ x : constraintKernel g.val, ψ (∑ i, completion Q z (x.val i))) /
          (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^m) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin n → K)) d) ≤
      (Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin) + d) *
        ∑ u : Fin (d+1),
          (16 * (Fintype.card K : ℝ)^(u.val*(d-u.val)) *
            ((Fintype.card K : ℝ)^(u.val*(a*n -
              a*Module.finrank K (LinearMap.range Q.polarBilin))))⁻¹) *
            (((Fintype.card K : ℝ)^(a*Module.finrank K (LinearMap.range Q.polarBilin) -
              2*u.val))⁻¹)^m := by
  let V₀ := Fin a → Fin n → K
  let Ω := InjectiveSample K (Module.Dual K V₀) d
  let U := LinearMap.range (QuadraticMap.pi (fun _ : Fin a => Q)).polarBilin
  let r := Module.finrank K (LinearMap.range Q.polarBilin)
  let P : ℝ := (Fintype.card K : ℝ)^(r+d)
  let f : ℕ → ℝ := fun u => (((Fintype.card K : ℝ)^(a*r-2*u))⁻¹)^m
  have hN : Module.finrank K (Module.Dual K V₀) = a*n := by
    rw [Subspace.dual_finrank_eq]
    dsimp [V₀]
    simp [Module.finrank_pi_fintype]
  have hU : Module.finrank K U = a*r := pi_polar_rank Q a
  have hb := invariant_intersection_weight_average_le U d (by rwa [hN]) f
    (fun _ => by dsimp [f]; positivity)
  rw [hN, hU] at hb
  have hp (g : Ω) := diagonal_moment_on_constraint_kernel_le i₀ Q g.val g.property ψ hψ m hm
  have hs : (∑ g : Ω,
      ∑ z : Fin n → K,
        (‖(∑ x : constraintKernel g.val, ψ (∑ i, completion Q z (x.val i))) /
          (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^m) ≤
      P * ∑ g : Ω, f (Module.finrank K ↥(LinearMap.range g.val ⊓ U)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun g _ => hp g)
  calc
    _ ≤ (P * ∑ g : Ω, f (Module.finrank K ↥(LinearMap.range g.val ⊓ U))) / Nat.card Ω :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = P * ((∑ g : Ω, f (Module.finrank K ↥(LinearMap.range g.val ⊓ U))) / Nat.card Ω) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by dsimp [P]; positivity)

end Mathproof.Problem18InvariantIntersectionAverage20260930
end

-- Module 62/1686: Mathproof.Meta.Problem18PureDiagonalInvariantAverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PureDiagonalInvariantAverage20260930

set_option maxHeartbeats 800000

open scoped BigOperators Matrix
open Classical
open Mathproof.Problem18PureDiagonalAverage20260930
open Mathproof.Problem18ConstraintSampleBridge20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18RepeatedDiagonal20260930

attribute [local instance]
  Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def constraintDiagonalWeight {a b d : ℕ}
    (ψ : AddChar K ℂ)
    (g : (Fin d → K) →ₗ[K] Module.Dual K (Fin a → Fin b → K))
    (z : Fin b → K) (m : ℕ) : ℝ :=
  (‖(∑ x : constraintKernel g,
      ψ (∑ i, completion (0 : QuadraticForm K (Fin b → K)) z (x.val i))) /
    (Fintype.card (constraintKernel g) : ℂ)‖^2)^m

theorem constraintDiagonalWeight_constraintMapEquiv_of_eq (a b d : ℕ)
    (ψ : AddChar K ℂ) (M : Matrix (Fin d) (Fin a × Fin b) K)
    (z : Fin b → K) (w : Fin a × Fin b → K)
    (hw : ∀ ij, w ij = z ij.2) (m : ℕ) :
    constraintDiagonalWeight ψ (constraintMapEquiv (K := K) a b d M) z m =
      diagonalWeight ψ M w m := by
  letI : DecidableEq (Fin a × Fin b) := Classical.decEq _
  let e := constraintKernelEquiv (K := K) a b d M
  have hs :
      (∑ y : constraintKernel (constraintMapEquiv (K := K) a b d M),
        ψ (∑ i, completion (0 : QuadraticForm K (Fin b → K)) z (y.val i))) =
      ∑ x : LinearMap.ker M.mulVecLin,
        ψ (∑ i, w i * (x.val i)^2) := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro x hx
    apply congrArg ψ
    simp [e, constraintKernelEquiv, completion, Fintype.sum_prod_type, hw]
  have hc :
      Fintype.card (LinearMap.ker M.mulVecLin) =
        Fintype.card (constraintKernel (constraintMapEquiv (K := K) a b d M)) :=
    Fintype.card_congr e.toEquiv
  have hmean :
      (∑ y : constraintKernel (constraintMapEquiv (K := K) a b d M),
          ψ (∑ i, completion (0 : QuadraticForm K (Fin b → K)) z (y.val i))) /
          (Fintype.card (constraintKernel (constraintMapEquiv (K := K) a b d M)) : ℂ) =
        (∑ x : LinearMap.ker M.mulVecLin, ψ (∑ i, w i * (x.val i)^2)) /
          (Fintype.card (LinearMap.ker M.mulVecLin) : ℂ) := by
    exact congrArg₂ (fun u v : ℂ => u / v) hs (by exact_mod_cast hc.symm)
  unfold constraintDiagonalWeight diagonalWeight
  exact congrArg (fun u : ℂ => (‖u‖^2)^m) hmean

theorem constraintDiagonalWeight_constraintMapEquiv (a b d : ℕ)
    (ψ : AddChar K ℂ) (M : Matrix (Fin d) (Fin a × Fin b) K)
    (z : Fin b → K) (m : ℕ) :
    constraintDiagonalWeight ψ (constraintMapEquiv (K := K) a b d M) z m =
      diagonalWeight ψ M (fun ij => z ij.2) m := by
  let w : Fin a × Fin b → K := fun ij => z ij.2
  change constraintDiagonalWeight ψ (constraintMapEquiv (K := K) a b d M) z m =
    diagonalWeight ψ M w m
  convert constraintDiagonalWeight_constraintMapEquiv_of_eq a b d ψ M z w
    (fun _ => rfl) m using 1

/-- The rank-zero repeated-block Fourier energy, transported to the exact
uniform injective-dual-map sample used by the invariant intersection bound. -/
theorem repeated_pure_diagonal_injective_average_le (a b d : ℕ) (i₀ : Fin a)
    (hd : d ≤ a*b) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑ z : {z : Fin b → K // z ≠ 0},
        constraintDiagonalWeight ψ g.val z.val m) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
        4 * (Fintype.card K : ℝ)^(b+d) / (Fintype.card K : ℝ)^(a*b) := by
  let e := constraintSampleEquiv (K := K) a b d
  have h := repeated_pure_diagonal_energy_average_le
    (K := K) a b d i₀ hd ψ hψ m hm
  rw [← Nat.card_congr e]
  rw [← Equiv.sum_comp e]
  change (∑ M : ConstraintSample K d (Fin a × Fin b),
      ∑ z : {z : Fin b → K // z ≠ 0},
        constraintDiagonalWeight ψ (constraintMapEquiv (K := K) a b d M.val) z.val m) /
      Nat.card (ConstraintSample K d (Fin a × Fin b)) ≤ _
  simp_rw [constraintDiagonalWeight_constraintMapEquiv]
  convert h using 1 <;> congr! (postTransparency := .reducible)

end Mathproof.Problem18PureDiagonalInvariantAverage20260930
end

-- Module 63/1686: Mathproof.Meta.Problem18AlternatingCounts20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AlternatingCounts20260930

open scoped BigOperators Matrix
open Matrix
variable {K : Type*} [Field K]

abbrev AltMat (n : ℕ) (K : Type*) [Field K] :=
  {A : Matrix (Fin n) (Fin n) K // A.toBilin'.IsAlt}

theorem finite_field_subspace_count_bound_four [Fintype K] (n k : ℕ)
    (hk : k ≤ n) :
    (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = k} : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^ (k * (n - k)) :=
  Mathproof.Problem18Grassmann20260929.subspace_card_bound n k hk

theorem subspace_matrix_retraction_narrow {n r : ℕ}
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

theorem card_strictPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem alt_transpose_eq_neg {n : ℕ} (A : AltMat n K) : A.valᵀ = -A.val := by
  ext i j
  simpa using (A.property.neg_eq (Pi.single i 1) (Pi.single j 1)).symm

def altToStrict {n : ℕ} (A : AltMat n K) :
    {p : Fin n × Fin n // p.1 < p.2} → K := fun p => A.val p.1.1 p.1.2

theorem altToStrict_injective {n : ℕ} :
    Function.Injective (altToStrict (K := K) (n := n)) := by
  intro A B h
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact congrFun h ⟨(i, j), hij⟩
  · subst j
    have hA := A.property.self_eq_zero (Pi.single i 1)
    have hB := B.property.self_eq_zero (Pi.single i 1)
    simpa using hA.trans hB.symm
  · have hu : A.val j i = B.val j i := congrFun h ⟨(j, i), hij⟩
    have hA : -A.val i j = A.val j i := by
      simpa using A.property.neg_eq (Pi.single i 1) (Pi.single j 1)
    have hB : -B.val i j = B.val j i := by
      simpa using B.property.neg_eq (Pi.single i 1) (Pi.single j 1)
    apply neg_injective
    exact hA.trans (hu.trans hB.symm)

theorem altMat_card_le [Fintype K] (n : ℕ) :
    Nat.card (AltMat n K) ≤ Nat.card K ^ (n.choose 2) := by
  calc
    Nat.card (AltMat n K) ≤
        Nat.card ({p : Fin n × Fin n // p.1 < p.2} → K) :=
      Nat.card_le_card_of_injective altToStrict altToStrict_injective
    _ = Nat.card K ^ (n.choose 2) := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card
        (α := {p : Fin n × Fin n // p.1 < p.2}),
        card_strictPairs]

theorem alternating_image_card_le [Fintype K] {n r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : Module.finrank K W = r) :
    Nat.card {A : AltMat n K // LinearMap.range A.val.mulVecLin ≤ W} ≤
      Nat.card (AltMat r K) := by
  classical
  obtain ⟨X, E, hXE⟩ := subspace_matrix_retraction_narrow W hW
  let S := {A : AltMat n K // LinearMap.range A.val.mulVecLin ≤ W}
  have hleft (A : S) : X * E * A.val.val = A.val.val := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (X * E * A.val.val) *ᵥ v = A.val.val *ᵥ v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hXE _ (A.property ⟨v, rfl⟩)
  have hrec (A : S) : X * (E * A.val.val * Eᵀ) * Xᵀ = A.val.val := by
    have ha := alt_transpose_eq_neg A.val
    have hr := congrArg Matrix.transpose (hleft A)
    simp only [Matrix.transpose_mul, ha, neg_mul] at hr
    have hr'' : -(A.val.val * Eᵀ * Xᵀ) = -A.val.val := by
      simpa only [Matrix.mul_assoc] using hr
    have hr' : A.val.val * Eᵀ * Xᵀ = A.val.val := neg_injective hr''
    calc
      _ = (X * E * A.val.val) * Eᵀ * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = A.val.val * Eᵀ * Xᵀ := by rw [hleft A]
      _ = A.val.val := hr'
  let f : S → AltMat r K := fun A =>
    ⟨E * A.val.val * Eᵀ, by
      have hform : (E * A.val.val * Eᵀ).toBilin' =
          A.val.val.toBilin'.comp Eᵀ.toLin' Eᵀ.toLin' := by
        symm
        simpa using Matrix.toBilin'_comp A.val.val Eᵀ Eᵀ
      rw [hform]
      exact fun x => A.val.property.self_eq_zero (Eᵀ.toLin' x)⟩
  apply Nat.card_le_card_of_injective f
  intro A B h
  apply Subtype.ext
  apply Subtype.ext
  exact (hrec A).symm.trans ((congrArg (fun H : AltMat r K =>
    X * H.val * Xᵀ) h).trans (hrec B))

theorem alternating_rank_card_le_subspaces [Fintype K] (n r : ℕ) :
    Nat.card {A : AltMat n K // A.val.rank = r} ≤
      Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} *
        Nat.card (AltMat r K) := by
  classical
  let S := {A : AltMat n K // A.val.rank = r}
  let G := {W : Submodule K (Fin n → K) // Module.finrank K W = r}
  let f : S → G := fun A => ⟨LinearMap.range A.val.val.mulVecLin, A.property⟩
  have hf (W : G) : Nat.card {A : S // f A = W} ≤ Nat.card (AltMat r K) := by
    let g : {A : S // f A = W} →
        {A : AltMat n K // LinearMap.range A.val.mulVecLin ≤ W.val} := fun A =>
      ⟨A.val.val, (congrArg Subtype.val A.property).le⟩
    have hg : Function.Injective g := by
      intro A B h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      simpa only [g] using congrArg (fun z => z.val.val) h
    exact (Nat.card_le_card_of_injective g hg).trans
      (alternating_image_card_le W.val W.property)
  let : Fintype G := Fintype.ofFinite G
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at he
  simp only [Nat.card_eq_fintype_card] at hf ⊢
  rw [← he]
  calc
    _ ≤ ∑ _W : G, Fintype.card (AltMat r K) := Finset.sum_le_sum (fun W _ => hf W)
    _ = _ := by simp [G]

theorem alternating_rank_count_bound [Fintype K] (n r : ℕ) (hr : r ≤ n) :
    (Nat.card {A : AltMat n K // A.val.rank = r} : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^ (r * (n - r) + r.choose 2) := by
  have hs := finite_field_subspace_count_bound_four (K := K) n r hr
  have hc := altMat_card_le (K := K) r
  have hb := alternating_rank_card_le_subspaces (K := K) n r
  have hbc := hb.trans (Nat.mul_le_mul_left _ hc)
  have hbR : (Nat.card {A : AltMat n K // A.val.rank = r} : ℝ) ≤
      (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
        (Fintype.card K : ℝ) ^ (r.choose 2) := by
    have hbR' : (Nat.card {A : AltMat n K // A.val.rank = r} : ℝ) ≤
        (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
          (Nat.card K : ℝ) ^ (r.choose 2) := by
      exact_mod_cast hbc
    simpa only [Nat.card_eq_fintype_card] using hbR'
  calc
    _ ≤ (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
        (Fintype.card K : ℝ) ^ (r.choose 2) := hbR
    _ ≤ (4 * (Fintype.card K : ℝ) ^ (r * (n-r))) *
        (Fintype.card K : ℝ) ^ (r.choose 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]

end Mathproof.Problem18AlternatingCounts20260930
end

