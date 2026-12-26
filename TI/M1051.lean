/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1001

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1199/1686: Mathproof.Meta.Problem18Claude.Problem18BertiniTwoVariable20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BertiniTwoVariable20261001

/-! Item 10, Bertini step: Lemma B2 (two-variable Bertini–Noether), pieces B2-c and B2-d.

Dependency chain (from LEAD-BERTINI-PLAN.md): Core (generic hyperplane section of an
irreducible hypersurface stays geometrically irreducible) ⇐ Core' (function-field form:
`Ω(u')(w')` algebraically closed in `K(u')`) ⇐ B2 (`k(u, x + u y)` is algebraically closed in
`F(u)` for `k` algebraically closed, `x, y` algebraically independent, `u` transcendental over
`F`). B2-a (algebraic closedness survives adjoining a transcendental) and B2-b (the `p`-th power
step) are in `Problem18BertiniRatFuncClosure20261001`.

B2-c (`mem_adjoin_of_forall_fixes`): Galois descent for the second generic copy. If `z, w` are
separable over `P` inside an algebraically closed `Ω`, and every `P`-automorphism of the
algebraic closure of `P` in `Ω` fixing `z` fixes `w`, then `w ∈ P(z)`. -/

open IntermediateField

section GC

variable {P Ω : Type*} [Field P] [Field Ω] [Algebra P Ω]

/-- **B2-c (Galois descent).** -/
theorem mem_adjoin_of_forall_fixes [IsAlgClosed Ω] {z w : Ω}
    (hz : IsSeparable P z) (hw : IsSeparable P w)
    (h : ∀ g : algebraicClosure P Ω ≃ₐ[P] algebraicClosure P Ω,
      ∀ z' w' : algebraicClosure P Ω, (z' : Ω) = z → (w' : Ω) = w → g z' = z' → g w' = w') :
    w ∈ IntermediateField.adjoin P {z} := by
  classical
  have hzL : z ∈ algebraicClosure P Ω := mem_algebraicClosure_iff'.mpr hz.isIntegral
  have hwL : w ∈ algebraicClosure P Ω := mem_algebraicClosure_iff'.mpr hw.isIntegral
  set z' : algebraicClosure P Ω := ⟨z, hzL⟩ with hz'def
  set w' : algebraicClosure P Ω := ⟨w, hwL⟩ with hw'def
  have hz' : IsSeparable P z' := by
    unfold IsSeparable
    rw [← minpoly.algHom_eq (algebraicClosure P Ω).val Subtype.val_injective]
    exact hz
  have hw' : IsSeparable P w' := by
    unfold IsSeparable
    rw [← minpoly.algHom_eq (algebraicClosure P Ω).val Subtype.val_injective]
    exact hw
  set S := separableClosure P (algebraicClosure P Ω) with hSdef
  have hzS : z' ∈ S := mem_separableClosure_iff.mpr hz'
  have hwS : w' ∈ S := mem_separableClosure_iff.mpr hw'
  set z'' : S := ⟨z', hzS⟩ with hz''def
  set w'' : S := ⟨w', hwS⟩ with hw''def
  have hz'' : IsSeparable P z'' := by
    unfold IsSeparable
    rw [← minpoly.algHom_eq S.val Subtype.val_injective]
    exact hz'
  have hw'' : IsSeparable P w'' := by
    unfold IsSeparable
    rw [← minpoly.algHom_eq S.val Subtype.val_injective]
    exact hw'
  set K₁ : IntermediateField P S := IntermediateField.adjoin P {z'', w''} with hK₁
  haveI : FiniteDimensional P K₁ := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hz''.isIntegral
    · rw [Set.mem_singleton_iff.mp hx]
      exact hw''.isIntegral
  set Q := normalClosure P K₁ S with hQdef
  have hzQ : z'' ∈ Q := IntermediateField.le_normalClosure K₁
    (IntermediateField.subset_adjoin P _ (Set.mem_insert _ _))
  have hwQ : w'' ∈ Q := IntermediateField.le_normalClosure K₁
    (IntermediateField.subset_adjoin P _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  set zQ : Q := ⟨z'', hzQ⟩ with hzQdef
  set wQ : Q := ⟨w'', hwQ⟩ with hwQdef
  have hcomm : ∀ (g : Q ≃ₐ[P] Q) (x : Q),
      ((g.liftNormal S).liftNormal (algebraicClosure P Ω)) ((x : S) : algebraicClosure P Ω) =
        ((g x : S) : algebraicClosure P Ω) := by
    intro g x
    have e1 := (g.liftNormal S).liftNormal_commutes (algebraicClosure P Ω) (x : S)
    have e2 := g.liftNormal_commutes S x
    simp only [IntermediateField.algebraMap_apply] at e1 e2
    rw [e1, e2]
  have hmemQ : wQ ∈ IntermediateField.adjoin P {zQ} := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin P {zQ}),
      IntermediateField.mem_fixedField_iff]
    intro g hg
    have hgz : g zQ = zQ :=
      (_root_.mem_fixingSubgroup_iff _).mp hg zQ (IntermediateField.mem_adjoin_simple_self P zQ)
    have hz2 : ((g.liftNormal S).liftNormal (algebraicClosure P Ω)) z' = z' := by
      have e := hcomm g zQ
      rw [hgz] at e
      exact e
    have hw2 := h _ z' w' rfl rfl hz2
    have e := hcomm g wQ
    rw [show ((wQ : S) : algebraicClosure P Ω) = w' from rfl, hw2] at e
    exact Subtype.ext (Subtype.ext e.symm)
  let φ : Q →ₐ[P] Ω := (algebraicClosure P Ω).val.comp (S.val.comp Q.val)
  have hφ := IntermediateField.adjoin_map P {zQ} φ
  rw [Set.image_singleton] at hφ
  have hw_mem : w ∈ (IntermediateField.adjoin P {zQ}).map φ := ⟨wQ, hmemQ, rfl⟩
  rw [hφ] at hw_mem
  exact hw_mem

end GC

section Helpers

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- B2-a in intermediate-field form: if `A ≤ L` are intermediate fields over `k`, `A` infinite and
algebraically closed in `L`, and `s` is transcendental over `L`, then `A(s)` is algebraically
closed in `L(s)`. -/
theorem mem_adjoin_union_of_isAlgebraic (A L : IntermediateField k Ω) (hAL : A ≤ L) [Infinite A]
    (hA : ∀ x ∈ L, IsAlgebraic A x → x ∈ A) {s : Ω} (hs : Transcendental L s) {w : Ω}
    (hw : w ∈ IntermediateField.adjoin k ((L : Set Ω) ∪ {s}))
    (halg : IsAlgebraic (IntermediateField.adjoin k ((A : Set Ω) ∪ {s})) w) :
    w ∈ IntermediateField.adjoin k ((A : Set Ω) ∪ {s}) := by
  set L' : IntermediateField A Ω := IntermediateField.extendScalars hAL with hL'
  have hK : ∀ x : L', IsAlgebraic A x → ∃ b : A, algebraMap A L' b = x := by
    intro x hx
    have hx' : IsAlgebraic A (x : Ω) := hx.algHom L'.val
    exact ⟨⟨x, hA x x.2 hx'⟩, Subtype.ext rfl⟩
  have hs' : Transcendental L' s := hs
  have hw' : w ∈ IntermediateField.adjoin L' {s} := by
    have e1 := IntermediateField.restrictScalars_adjoin A L' ({s} : Set Ω)
    have e2 := IntermediateField.restrictScalars_adjoin k A ((L' : Set Ω) ∪ {s})
    have e3 : (A : Set Ω) ∪ ((L' : Set Ω) ∪ {s}) = (L : Set Ω) ∪ {s} := by
      rw [IntermediateField.coe_extendScalars]
      exact Set.union_eq_right.mpr (fun a ha => Or.inl (hAL ha))
    have h4 : w ∈ ((IntermediateField.adjoin L' {s}).restrictScalars A).restrictScalars k := by
      rw [e1, e2, e3]
      exact hw
    exact h4
  have e4 := IntermediateField.restrictScalars_adjoin k A ({s} : Set Ω)
  have halg' : IsAlgebraic (IntermediateField.adjoin A {s}) w := by
    rw [← e4] at halg
    exact halg
  have h5 := Problem18BertiniRatFuncClosure20261001.mem_adjoin_of_isAlgebraic L' hK hs' hw' halg'
  rw [← e4]
  exact h5

/-- Over an algebraically closed field, algebraic elements are scalars. -/
theorem exists_eq_algebraMap_of_isAlgebraic [IsAlgClosed k] {x : Ω} (hx : IsAlgebraic k x) :
    ∃ c : k, algebraMap k Ω c = x :=
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))

/-- Algebraicity over a smaller intermediate field gives algebraicity over a larger one. -/
theorem isAlgebraic_of_le {A B : IntermediateField k Ω} (h : A ≤ B) {a : Ω}
    (ha : IsAlgebraic A a) : IsAlgebraic B a := by
  obtain ⟨p, hp0, hpa⟩ := ha
  refine ⟨p.map (IntermediateField.inclusion h : A →+* B),
    (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).injective).mpr hp0, ?_⟩
  have hcomp : (algebraMap B Ω).comp (IntermediateField.inclusion h : A →+* B) = algebraMap A Ω :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact hpa

/-- The algebraic matroid closure is algebraicity over the adjoined intermediate field. -/
theorem mem_matroid_closure_iff (s : Set Ω) (a : Ω) :
    a ∈ (AlgebraicIndependent.matroid k Ω).closure s ↔
      IsAlgebraic (IntermediateField.adjoin k s) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    IntermediateField.isAlgebraic_adjoin_iff]

theorem mem_closure_of_mem_adjoin {S : Set Ω} {a : Ω} (ha : a ∈ IntermediateField.adjoin k S) :
    a ∈ (AlgebraicIndependent.matroid k Ω).closure S :=
  (mem_matroid_closure_iff S a).mpr
    (isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin k S))

/-- Independent sets inside the closure of `X` have at most `|X|` elements. -/
theorem encard_le_of_subset_closure {I X : Set Ω} (hI : AlgebraicIndepOn k id I)
    (h : I ⊆ (AlgebraicIndependent.matroid k Ω).closure X) : I.encard ≤ X.encard :=
  ((show (AlgebraicIndependent.matroid k Ω).Indep I from hI).encard_le_eRk_of_subset h).trans
    ((Matroid.eRk_closure_eq _ X).le.trans (Matroid.eRk_le_encard _ X))

end Helpers

section Independence

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem algebraicIndepOn_insert_of_transcendental {I : Set Ω} {e : Ω} (hI : AlgebraicIndepOn k id I)
    (htr : Transcendental (IntermediateField.adjoin k I) e) :
    AlgebraicIndepOn k id (insert e I) := by
  refine hI.insert ?_
  rw [Set.image_id]
  exact IntermediateField.transcendental_adjoin_iff.mp htr

theorem false_of_subset_closure {I X : Set Ω} (hI : AlgebraicIndepOn k id I)
    (hlt : X.encard < I.encard) (h : I ⊆ (AlgebraicIndependent.matroid k Ω).closure X) : False :=
  absurd (encard_le_of_subset_closure hI h) (not_le.mpr hlt)

theorem subset_matroid_closure (X : Set Ω) :
    X ⊆ (AlgebraicIndependent.matroid k Ω).closure X :=
  (AlgebraicIndependent.matroid k Ω).subset_closure X (Set.subset_univ _)

theorem closure_le_of_subset {X Y : Set Ω}
    (h : X ⊆ (AlgebraicIndependent.matroid k Ω).closure Y) :
    (AlgebraicIndependent.matroid k Ω).closure X ⊆ (AlgebraicIndependent.matroid k Ω).closure Y :=
  Matroid.closure_subset_closure_of_subset_closure h

/-- The four elements `v, u, x, y` are algebraically independent and distinct. -/
theorem indep_four {F : IntermediateField k Ω} {x y u v : Ω} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : AlgebraicIndependent k ![x, y]) (hu : Transcendental F u)
    (hv : Transcendental (IntermediateField.adjoin F {u}) v) :
    AlgebraicIndepOn k id ({v, u, x, y} : Set Ω) ∧ v ∉ ({u, x, y} : Set Ω) ∧
      u ∉ ({x, y} : Set Ω) ∧ x ≠ y := by
  have hne : x ≠ y := by
    have := hxy.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simpa using this
  have h2 : AlgebraicIndepOn k id ({x, y} : Set Ω) := by
    refine hxy.to_subtype_range' ?_
    ext a
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have hle1 : IntermediateField.adjoin k ({x, y} : Set Ω) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  have hFu : ∀ a ∈ F, a ∈ IntermediateField.adjoin F ({u} : Set Ω) := fun a ha =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({u} : Set Ω)) ⟨a, ha⟩
  have huF : ∀ a ∈ F, a ≠ u := by
    rintro a ha rfl
    exact hu (isAlgebraic_algebraMap (⟨a, ha⟩ : F))
  have hux : u ∉ ({x, y} : Set Ω) := by
    rintro (h | h)
    · exact huF x hx h.symm
    · exact huF y hy h.symm
  have h3 : AlgebraicIndepOn k id ({u, x, y} : Set Ω) := by
    refine algebraicIndepOn_insert_of_transcendental h2 ?_
    intro halg
    exact hu (isAlgebraic_of_le hle1 halg)
  have hle2 : IntermediateField.adjoin k ({u, x, y} : Set Ω) ≤
      (IntermediateField.adjoin F ({u} : Set Ω)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl | rfl
    · exact IntermediateField.mem_adjoin_simple_self F a
    · exact hFu a hx
    · exact hFu a hy
  have hvU : ∀ a ∈ IntermediateField.adjoin F ({u} : Set Ω), a ≠ v := by
    rintro a ha rfl
    exact hv (isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin F ({u} : Set Ω)))
  have hvx : v ∉ ({u, x, y} : Set Ω) := by
    rintro (h | h | h)
    · exact hvU u (IntermediateField.mem_adjoin_simple_self F u) h.symm
    · exact hvU x (hFu x hx) h.symm
    · exact hvU y (hFu y hy) h.symm
  have h4 : AlgebraicIndepOn k id ({v, u, x, y} : Set Ω) := by
    refine algebraicIndepOn_insert_of_transcendental h3 ?_
    intro halg
    exact hv (isAlgebraic_of_le hle2 halg)
  exact ⟨h4, hvx, hux, hne⟩

theorem encard_three {u x y : Ω} (hux : u ∉ ({x, y} : Set Ω)) (hne : x ≠ y) :
    ({u, x, y} : Set Ω).encard = 3 := by
  rw [Set.encard_insert_of_notMem hux, Set.encard_pair hne]
  rfl

theorem encard_four {v u x y : Ω} (hvx : v ∉ ({u, x, y} : Set Ω)) (hux : u ∉ ({x, y} : Set Ω))
    (hne : x ≠ y) : ({v, u, x, y} : Set Ω).encard = 4 := by
  rw [Set.encard_insert_of_notMem hvx, encard_three hux hne]
  rfl

theorem encard_pair_le (a b : Ω) : ({a, b} : Set Ω).encard ≤ 2 := by
  refine (Set.encard_insert_le _ _).trans ?_
  rw [Set.encard_singleton]
  rfl

theorem encard_triple_le (a b c : Ω) : ({a, b, c} : Set Ω).encard ≤ 3 := by
  refine (Set.encard_insert_le _ _).trans ?_
  calc ({b, c} : Set Ω).encard + 1 ≤ 2 + 1 := add_le_add (encard_pair_le b c) le_rfl
    _ = 3 := rfl

/-- **Fact (a).** `y ∉ k(u, x + u y)`. -/
theorem not_mem_adjoin_y {x y u : Ω} (h3 : AlgebraicIndepOn k id ({u, x, y} : Set Ω))
    (hux : u ∉ ({x, y} : Set Ω)) (hne : x ≠ y) :
    y ∉ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) := by
  intro hyE
  have huE : u ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have htE : x + u * y ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hxE : x ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) := by
    have h := sub_mem htE (mul_mem huE hyE)
    rwa [add_sub_cancel_right] at h
  refine false_of_subset_closure (X := ({u, x + u * y} : Set Ω)) h3 ?_ ?_
  · rw [encard_three hux hne]
    exact lt_of_le_of_lt (encard_pair_le _ _) (by norm_num)
  · intro a ha
    rcases ha with rfl | rfl | rfl
    · exact mem_closure_of_mem_adjoin huE
    · exact mem_closure_of_mem_adjoin hxE
    · exact mem_closure_of_mem_adjoin hyE

/-- **Fact (b).** `u` and `x + u y` are algebraically independent. -/
theorem indep_u_t {x y u : Ω} (h3 : AlgebraicIndepOn k id ({u, x, y} : Set Ω))
    (hux : u ∉ ({x, y} : Set Ω)) (hne : x ≠ y) :
    AlgebraicIndependent k ![u, x + u * y] := by
  have hcl : x + u * y ∉ (AlgebraicIndependent.matroid k Ω).closure {u} := by
    intro htc
    have htc' : x + u * y ∈ (AlgebraicIndependent.matroid k Ω).closure {u, y} :=
      (AlgebraicIndependent.matroid k Ω).closure_subset_closure
        (Set.singleton_subset_iff.mpr (Set.mem_insert u {y})) htc
    have hxa : x ∈ IntermediateField.adjoin k ({x + u * y, u, y} : Set Ω) := by
      have h := sub_mem
        (IntermediateField.subset_adjoin k ({x + u * y, u, y} : Set Ω) (Set.mem_insert _ _))
        (mul_mem
          (IntermediateField.subset_adjoin k ({x + u * y, u, y} : Set Ω)
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (IntermediateField.subset_adjoin k ({x + u * y, u, y} : Set Ω)
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
      rwa [add_sub_cancel_right] at h
    have hxc : x ∈ (AlgebraicIndependent.matroid k Ω).closure {u, y} := by
      have := mem_closure_of_mem_adjoin hxa
      rwa [Matroid.closure_insert_eq_of_mem_closure htc'] at this
    refine false_of_subset_closure (X := ({u, y} : Set Ω)) h3 ?_ ?_
    · rw [encard_three hux hne]
      exact lt_of_le_of_lt (encard_pair_le _ _) (by norm_num)
    · intro a ha
      rcases ha with rfl | rfl | rfl
      · exact subset_matroid_closure _ (Set.mem_insert _ _)
      · exact hxc
      · exact subset_matroid_closure _ (Set.mem_insert_of_mem _ rfl)
  have hne' : u ≠ x + u * y := by
    intro h
    apply hcl
    rw [← h]
    exact subset_matroid_closure _ rfl
  have h1 : AlgebraicIndepOn k id ({u} : Set Ω) :=
    (show (AlgebraicIndependent.matroid k Ω).Indep _ from h3).subset
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have h2 : AlgebraicIndepOn k id ({x + u * y, u} : Set Ω) := by
    refine algebraicIndepOn_insert_of_transcendental h1 ?_
    intro halg
    exact hcl ((mem_matroid_closure_iff _ _).mpr halg)
  let f : Fin 2 → ({x + u * y, u} : Set Ω) :=
    ![⟨u, Set.mem_insert_of_mem _ rfl⟩, ⟨x + u * y, Set.mem_insert _ _⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Subtype.ext_iff, hne', hne'.symm]
  have h5 := (show AlgebraicIndependent k (Subtype.val : ({x + u * y, u} : Set Ω) → Ω) from h2).comp f hf
  convert h5 using 1
  ext i
  fin_cases i <;> rfl

/-- **Fact (c).** `x + v y` is transcendental over `M(v)` whenever `M ⊆ cl{u, x + u y}`. -/
theorem transcendental_s {x y u v : Ω} (h4 : AlgebraicIndepOn k id ({v, u, x, y} : Set Ω))
    (hcard : ({v, u, x, y} : Set Ω).encard = 4) (M : IntermediateField k Ω)
    (hM : ∀ m ∈ M, m ∈ (AlgebraicIndependent.matroid k Ω).closure {u, x + u * y})
    (hu0 : u ≠ 0) (huv : u ≠ v) :
    Transcendental (IntermediateField.adjoin k ((M : Set Ω) ∪ {v})) (x + v * y) := by
  intro halg
  set X : Set Ω := {u, x + u * y, v} with hX
  set C := (AlgebraicIndependent.matroid k Ω).closure X with hC
  have hXC : X ⊆ C := subset_matroid_closure X
  have hMC : (M : Set Ω) ∪ {v} ⊆ C := by
    intro a ha
    rcases ha with ha | ha
    · refine (AlgebraicIndependent.matroid k Ω).closure_subset_closure ?_ (hM a ha)
      intro b hb
      rcases hb with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp ha]
      exact hXC (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hLC : ((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) :
      Set Ω) ⊆ C := by
    intro a ha
    have := mem_closure_of_mem_adjoin ha
    exact closure_le_of_subset hMC this
  have hsC : x + v * y ∈ C := by
    have h1 : x + v * y ∈ (AlgebraicIndependent.matroid k Ω).closure
        ((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) := by
      rw [mem_matroid_closure_iff, IntermediateField.adjoin_self]
      exact halg
    exact closure_le_of_subset hLC h1
  have hden : (1 : Ω) - v / u ≠ 0 := by
    intro h
    apply huv
    have : v / u = 1 := by linear_combination -h
    rw [div_eq_one_iff_eq hu0] at this
    exact this.symm
  have hxeq : x = ((x + v * y) - v * (x + u * y) / u) / (1 - v / u) := by
    rw [eq_div_iff hden]
    field_simp
    ring
  have hxa : x ∈ IntermediateField.adjoin k ({x + v * y, u, x + u * y, v} : Set Ω) := by
    have hs : x + v * y ∈ IntermediateField.adjoin k ({x + v * y, u, x + u * y, v} : Set Ω) :=
      IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    have hu' : u ∈ IntermediateField.adjoin k ({x + v * y, u, x + u * y, v} : Set Ω) :=
      IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have ht' : x + u * y ∈ IntermediateField.adjoin k ({x + v * y, u, x + u * y, v} : Set Ω) :=
      IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hv' : v ∈ IntermediateField.adjoin k ({x + v * y, u, x + u * y, v} : Set Ω) :=
      IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have h := div_mem (sub_mem hs (div_mem (mul_mem hv' ht') hu'))
      (sub_mem (one_mem _) (div_mem hv' hu'))
    rwa [← hxeq] at h
  have hsubC : ({x + v * y, u, x + u * y, v} : Set Ω) ⊆ C := by
    intro a ha
    rcases ha with rfl | ha
    · exact hsC
    · exact hXC ha
  have hxC : x ∈ C := closure_le_of_subset hsubC (mem_closure_of_mem_adjoin hxa)
  have hya : y ∈ IntermediateField.adjoin k ({x + u * y, x, u} : Set Ω) := by
    have hyeq : y = ((x + u * y) - x) / u := by
      field_simp
      ring
    have h := div_mem
      (sub_mem (IntermediateField.subset_adjoin k ({x + u * y, x, u} : Set Ω) (Set.mem_insert _ _))
        (IntermediateField.subset_adjoin k ({x + u * y, x, u} : Set Ω)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (IntermediateField.subset_adjoin k ({x + u * y, x, u} : Set Ω)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    rwa [← hyeq] at h
  have hsub2 : ({x + u * y, x, u} : Set Ω) ⊆ C := by
    intro a ha
    rcases ha with rfl | rfl | rfl
    · exact hXC (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact hxC
    · exact hXC (Set.mem_insert _ _)
  have hyC : y ∈ C := closure_le_of_subset hsub2 (mem_closure_of_mem_adjoin hya)
  refine false_of_subset_closure (X := X) h4 ?_ ?_
  · rw [hcard]
    exact lt_of_le_of_lt (encard_triple_le _ _ _) (by norm_num)
  · intro a ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hXC (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    · exact hXC (Set.mem_insert _ _)
    · exact hxC
    · exact hyC

end Independence

section Separability

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A simple root of a polynomial is separable. -/
theorem isSeparable_of_aeval_derivative {K : Type*} [Field K] [Algebra K Ω] {w : Ω}
    (p : Polynomial K) (hp : Polynomial.aeval w p = 0)
    (hp' : Polynomial.aeval w (Polynomial.derivative p) ≠ 0) : IsSeparable K w := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp'
  have hint : IsIntegral K w := (isAlgebraic_iff_isIntegral).mp ⟨p, hp0, hp⟩
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd
  obtain ⟨q, hq⟩ := minpoly.dvd K w hp
  apply hp'
  rw [hq, Polynomial.derivative_mul, hd, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

/-- Separability over a smaller intermediate field gives separability over a larger one. -/
theorem isSeparable_of_le {A B : IntermediateField k Ω} (h : A ≤ B) {a : Ω}
    (ha : IsSeparable A a) : IsSeparable B a := by
  have hcomp : (algebraMap B Ω).comp (IntermediateField.inclusion h : A →+* B) = algebraMap A Ω :=
    RingHom.ext fun _ => rfl
  have hmap : ∀ p : Polynomial A, Polynomial.aeval a (p.map (IntermediateField.inclusion h : A →+* B)) =
      Polynomial.aeval a p := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  refine isSeparable_of_aeval_derivative
    ((minpoly A a).map (IntermediateField.inclusion h : A →+* B)) ?_ ?_
  · rw [hmap, minpoly.aeval]
  · rw [Polynomial.derivative_map, hmap]
    exact ha.aeval_derivative_ne_zero (minpoly.aeval A a)

end Separability

section Sigma

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable (F : IntermediateField k Ω) {u v : Ω} (hu : Transcendental F u) (hvF : Transcendental F v)

/-- The `F`-algebra map `F(u) → Ω` with `u ↦ v`. -/
noncomputable def sigma : IntermediateField.adjoin F ({u} : Set Ω) →ₐ[F] Ω :=
  (IntermediateField.adjoin F ({v} : Set Ω)).val.comp
    ((RatFunc.algEquivOfTranscendental v hvF).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental u hu).symm.toAlgHom)

theorem sigma_gen : sigma F hu hvF (IntermediateField.AdjoinSimple.gen F u) = v := by
  simp [sigma, RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

theorem sigma_aeval (r : Polynomial F) :
    sigma F hu hvF (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F u) r) =
      Polynomial.aeval v r := by
  rw [← Polynomial.aeval_algHom_apply, sigma_gen]

theorem sigma_injective : Function.Injective (sigma F hu hvF) :=
  (sigma F hu hvF).toRingHom.injective

/-- The two images of the generating pair under the inclusion and under `σ`. -/
theorem sigma_adjoin_map {x y : Ω} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ S : Set (IntermediateField.adjoin F ({u} : Set Ω)),
      (IntermediateField.adjoin k S).map
          ((IntermediateField.adjoin F ({u} : Set Ω)).val.restrictScalars k) =
        IntermediateField.adjoin k ({u, x + u * y} : Set Ω) ∧
      (IntermediateField.adjoin k S).map ((sigma F hu hvF).restrictScalars k) =
        IntermediateField.adjoin k ({v, x + v * y} : Set Ω) := by
  let u' : IntermediateField.adjoin F ({u} : Set Ω) := IntermediateField.AdjoinSimple.gen F u
  let t' : IntermediateField.adjoin F ({u} : Set Ω) :=
    algebraMap F (IntermediateField.adjoin F ({u} : Set Ω)) ⟨x, hx⟩ +
      u' * algebraMap F (IntermediateField.adjoin F ({u} : Set Ω)) ⟨y, hy⟩
  have hσu : (sigma F hu hvF).restrictScalars k u' = v := sigma_gen F hu hvF
  have hσt : (sigma F hu hvF).restrictScalars k t' = x + v * y := by
    show sigma F hu hvF (algebraMap F (IntermediateField.adjoin F ({u} : Set Ω)) ⟨x, hx⟩ +
      u' * algebraMap F (IntermediateField.adjoin F ({u} : Set Ω)) ⟨y, hy⟩) = x + v * y
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, sigma_gen]
    rfl
  have hf1 : (IntermediateField.adjoin F ({u} : Set Ω)).val.restrictScalars k u' = u := rfl
  have hf2 : (IntermediateField.adjoin F ({u} : Set Ω)).val.restrictScalars k t' = x + u * y := rfl
  refine ⟨{u', t'}, ?_, ?_⟩
  · rw [IntermediateField.adjoin_map, Set.image_pair, hf1, hf2]
  · rw [IntermediateField.adjoin_map, Set.image_pair, hσu, hσt]

/-- `σ` maps `k(u, x + u y)` into `k(v, x + v y)`. -/
theorem sigma_mem_adjoin {x y : Ω} (hx : x ∈ F) (hy : y ∈ F)
    (c : IntermediateField.adjoin F ({u} : Set Ω))
    (hc : (c : Ω) ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) :
    sigma F hu hvF c ∈ IntermediateField.adjoin k ({v, x + v * y} : Set Ω) := by
  obtain ⟨S, h1, h2⟩ := sigma_adjoin_map F hu hvF hx hy
  rw [← h1] at hc
  obtain ⟨c', hc', hfc⟩ := hc
  have hcc : c' = c := Subtype.ext hfc
  rw [← h2]
  exact ⟨c', hc', by rw [hcc]; rfl⟩

/-- If `σ c ∈ k(v, x + v y)` then `c ∈ k(u, x + u y)`. -/
theorem sigma_preimage {x y : Ω} (hx : x ∈ F) (hy : y ∈ F)
    (c : IntermediateField.adjoin F ({u} : Set Ω))
    (hc : sigma F hu hvF c ∈ IntermediateField.adjoin k ({v, x + v * y} : Set Ω)) :
    (c : Ω) ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) := by
  obtain ⟨S, h1, h2⟩ := sigma_adjoin_map F hu hvF hx hy
  rw [← h2] at hc
  obtain ⟨c', hc', hσc⟩ := hc
  have hcc : c' = c := sigma_injective F hu hvF hσc
  rw [← h1]
  exact ⟨c', hc', by rw [hcc]; rfl⟩

end Sigma

section Transfer

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Transfer of algebraicity and separability along an injective ring map `s : U → Ω` which
carries `E ⊆ U` into `E'`. -/
theorem transfer_aux {F : IntermediateField k Ω} {U : IntermediateField F Ω}
    {E E' : IntermediateField k Ω} (s : U →+* Ω) (hEU : ∀ c ∈ E, c ∈ U)
    (hσ : ∀ c : U, (c : Ω) ∈ E → s c ∈ E') (z : U) :
    (IsAlgebraic E (z : Ω) → IsAlgebraic E' (s z)) ∧
    (IsSeparable E (z : Ω) → IsSeparable E' (s z)) := by
  let ι : E →+* U :=
    { toFun := fun c => ⟨c, hEU c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let σE : E →+* E' :=
    { toFun := fun c => ⟨s (ι c), hσ (ι c) c.2⟩
      map_one' := by
        apply Subtype.ext
        show s (ι 1) = 1
        rw [map_one, map_one]
      map_mul' := fun a b => by
        apply Subtype.ext
        show s (ι (a * b)) = s (ι a) * s (ι b)
        rw [map_mul, map_mul]
      map_zero' := by
        apply Subtype.ext
        show s (ι 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun a b => by
        apply Subtype.ext
        show s (ι (a + b)) = s (ι a) + s (ι b)
        rw [map_add, map_add] }
  have hsinj : Function.Injective s := s.injective
  have hc1 : (algebraMap E' Ω).comp σE = s.comp ι := RingHom.ext fun _ => rfl
  have hc2 : (U.val : U →+* Ω).comp ι = algebraMap E Ω := RingHom.ext fun _ => rfl
  have key1 : ∀ p : Polynomial E, Polynomial.aeval (s z) (p.map σE) = s (p.eval₂ ι z) := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1]
    exact (Polynomial.hom_eval₂ p ι s z).symm
  have key2 : ∀ p : Polynomial E, Polynomial.aeval (z : Ω) p = ((p.eval₂ ι z : U) : Ω) := by
    intro p
    have := Polynomial.hom_eval₂ p ι (U.val : U →+* Ω) z
    rw [hc2] at this
    rw [Polynomial.aeval_def]
    exact this.symm
  have hσE : Function.Injective σE := σE.injective
  constructor
  · rintro ⟨p, hp0, hpz⟩
    refine ⟨p.map σE, (Polynomial.map_ne_zero_iff hσE).mpr hp0, ?_⟩
    rw [key1]
    have h0 : p.eval₂ ι z = 0 := by
      apply Subtype.ext
      rw [← key2, hpz]
      rfl
    rw [h0, map_zero]
  · intro hsep
    have hpz : Polynomial.aeval (z : Ω) (minpoly E (z : Ω)) = 0 := minpoly.aeval _ _
    have hd : Polynomial.aeval (z : Ω) (Polynomial.derivative (minpoly E (z : Ω))) ≠ 0 :=
      Polynomial.Separable.aeval_derivative_ne_zero hsep hpz
    refine isSeparable_of_aeval_derivative ((minpoly E (z : Ω)).map σE) ?_ ?_
    · rw [key1]
      have h0 : (minpoly E (z : Ω)).eval₂ ι z = 0 := by
        apply Subtype.ext
        rw [← key2, hpz]
        rfl
      rw [h0, map_zero]
    · rw [Polynomial.derivative_map, key1]
      intro h
      apply hd
      rw [key2]
      have h1 : (Polynomial.derivative (minpoly E (z : Ω))).eval₂ ι z = 0 := by
        apply hsinj
        rw [h, map_zero]
      rw [h1]
      rfl

/-- Transfer of algebraicity and separability along `σ`. -/
theorem sigma_transfer (F : IntermediateField k Ω) {u v : Ω} (hu : Transcendental F u)
    (hvF : Transcendental F v) {x y : Ω} (hx : x ∈ F) (hy : y ∈ F)
    (hEU : ∀ c ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω),
      c ∈ IntermediateField.adjoin F ({u} : Set Ω))
    (z : IntermediateField.adjoin F ({u} : Set Ω)) :
    (IsAlgebraic (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) (z : Ω) →
      IsAlgebraic (IntermediateField.adjoin k ({v, x + v * y} : Set Ω)) (sigma F hu hvF z)) ∧
    (IsSeparable (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) (z : Ω) →
      IsSeparable (IntermediateField.adjoin k ({v, x + v * y} : Set Ω)) (sigma F hu hvF z)) :=
  transfer_aux (sigma F hu hvF : IntermediateField.adjoin F ({u} : Set Ω) →+* Ω) hEU
    (fun c hc => sigma_mem_adjoin F hu hvF hx hy c hc) z

end Transfer

section Insep

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Chain rule for a derivation of a commutative `k`-algebra along multivariate evaluation. -/
theorem derivation_aeval_ring {A : Type*} [CommRing A] [Algebra k A] {n : ℕ}
    (D : Derivation k A A) (v : Fin n → A) (P : MvPolynomial (Fin n) k) :
    D (MvPolynomial.aeval v P) =
      ∑ i, MvPolynomial.aeval v (MvPolynomial.pderiv i P) * D (v i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_add, map_add, add_mul]
  | mul_X P j hP =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hP, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum]
    have hterm : ∀ i, MvPolynomial.aeval v (MvPolynomial.pderiv i (P * MvPolynomial.X j)) *
        D (v i) = v j * (MvPolynomial.aeval v (MvPolynomial.pderiv i P) * D (v i)) +
          (if i = j then MvPolynomial.aeval v P * D (v j) else 0) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, MvPolynomial.aeval_X, Pi.single_apply]
      by_cases h : j = i
      · subst h
        simp only [if_true, map_one, mul_one]
        ring
      · have h' : ¬ i = j := fun e => h e.symm
        simp only [h, h', if_false, map_zero, mul_zero, zero_add]
        ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring

/-- **(F3) inside `F(u)`.** In characteristic `p`, if `w ∈ F(u)` and `w ^ p ∈ k(u, x + u y)` then
`w ∈ k(u, x + u y)`. The derivation `d/du` is realised as `Polynomial.derivative` on `F[X]`. -/
theorem mem_of_pow_char_mem_adjoin (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    (F : IntermediateField k Ω) {x y u : Ω} (hx : x ∈ F) (hy : y ∈ F) (hu : Transcendental F u)
    (hut : AlgebraicIndependent k ![u, x + u * y])
    (hyE : y ∉ IntermediateField.adjoin k (Set.range ![u, x + u * y]))
    {w : Ω} (hw : w ∈ IntermediateField.adjoin F ({u} : Set Ω))
    (hwp : w ^ p ∈ IntermediateField.adjoin k (Set.range ![u, x + u * y])) :
    w ∈ IntermediateField.adjoin k (Set.range ![u, x + u * y]) := by
  classical
  set E := IntermediateField.adjoin k (Set.range ![u, x + u * y]) with hE
  have hmemE : ∀ P : MvPolynomial (Fin 2) k, MvPolynomial.aeval ![u, x + u * y] P ∈ E := by
    intro P
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff F w).mp hw
  obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_range_iff k ![u, x + u * y] _).mp hwp
  by_cases hB : MvPolynomial.aeval ![u, x + u * y] B = 0
  · rw [hB, div_zero, pow_eq_zero_iff hp.out.ne_zero] at hAB
    rw [hAB]
    exact zero_mem E
  by_cases hb : Polynomial.aeval u b = 0
  · rw [hab, hb, div_zero]
    exact zero_mem E
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, map_zero])
  set x' : F := ⟨x, hx⟩ with hx'
  set y' : F := ⟨y, hy⟩ with hy'
  set vF : Fin 2 → Polynomial F :=
    ![Polynomial.X, Polynomial.C x' + Polynomial.X * Polynomial.C y'] with hvF
  let evU : Polynomial F →ₐ[k] Ω := (Polynomial.aeval u : Polynomial F →ₐ[F] Ω).restrictScalars k
  have hfun : (fun i => evU (vF i)) = ![u, x + u * y] := by
    funext i
    fin_cases i
    · simp [evU, hvF]
    · simp [evU, hvF, hx', hy']
      ring
  have hev : ∀ C : MvPolynomial (Fin 2) k,
      Polynomial.aeval u (MvPolynomial.aeval vF C) = MvPolynomial.aeval ![u, x + u * y] C := by
    intro C
    have h1 := congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] Ω => φ C)
      (MvPolynomial.comp_aeval (f := vF) evU)
    simp only [AlgHom.comp_apply] at h1
    rw [hfun] at h1
    exact h1
  set Ah := MvPolynomial.aeval vF A with hAh
  set Bh := MvPolynomial.aeval vF B with hBh
  have hwb : w * Polynomial.aeval u b = Polynomial.aeval u a := by
    rw [hab, div_mul_cancel₀ _ hb]
  have hwB : w ^ p * MvPolynomial.aeval ![u, x + u * y] B = MvPolynomial.aeval ![u, x + u * y] A := by
    rw [hAB, div_mul_cancel₀ _ hB]
  have hpoly : a ^ p * Bh = b ^ p * Ah := by
    have h2 : Polynomial.aeval u (a ^ p * Bh - b ^ p * Ah) = 0 := by
      rw [hAh, hBh, map_sub, map_mul, map_mul, map_pow, map_pow, hev, hev, ← hwb, ← hwB]
      ring
    have h3 : a ^ p * Bh - b ^ p * Ah = 0 := by
      by_contra h
      exact hu ⟨_, h, h2⟩
    exact sub_eq_zero.mp h3
  have hDpow : ∀ c : Polynomial F, Polynomial.derivative (c ^ p) = 0 := by
    intro c
    rw [Polynomial.derivative_pow, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]
  have hder := congrArg Polynomial.derivative hpoly
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul, hDpow, hDpow, zero_mul, zero_mul,
    zero_add, zero_add] at hder
  have hcross : Polynomial.derivative Ah * Bh - Ah * Polynomial.derivative Bh = 0 := by
    have h1 : b ^ p * (Polynomial.derivative Ah * Bh - Ah * Polynomial.derivative Bh) = 0 := by
      linear_combination (-Bh) * hder + (Polynomial.derivative Bh) * hpoly
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (pow_ne_zero _ hb0)
    · exact h
  let D : Derivation k (Polynomial F) (Polynomial F) :=
    (Polynomial.derivative' : Derivation F (Polynomial F) (Polynomial F)).restrictScalars k
  have hD : ∀ q, D q = Polynomial.derivative q := fun q => rfl
  have hchain : ∀ C : MvPolynomial (Fin 2) k, Polynomial.derivative (MvPolynomial.aeval vF C) =
      MvPolynomial.aeval vF (MvPolynomial.pderiv 0 C) +
        Polynomial.C y' * MvPolynomial.aeval vF (MvPolynomial.pderiv 1 C) := by
    intro C
    rw [← hD, derivation_aeval_ring, Fin.sum_univ_two, hD, hD]
    simp only [hvF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Polynomial.derivative_X, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, zero_add, mul_one, one_mul, mul_zero, add_zero]
    ring
  set P := B * MvPolynomial.pderiv 0 A - A * MvPolynomial.pderiv 0 B with hP
  set Q := B * MvPolynomial.pderiv 1 A - A * MvPolynomial.pderiv 1 B with hQ
  have hPQh : MvPolynomial.aeval vF P + Polynomial.C y' * MvPolynomial.aeval vF Q = 0 := by
    have h1 := hcross
    rw [hAh, hBh, hchain A, hchain B] at h1
    rw [hP, hQ]
    simp only [map_sub, map_mul]
    linear_combination h1
  have hPQ : MvPolynomial.aeval ![u, x + u * y] P + y * MvPolynomial.aeval ![u, x + u * y] Q = 0 := by
    have h1 := congrArg (Polynomial.aeval u) hPQh
    rw [map_add, map_mul, hev, hev, Polynomial.aeval_C, map_zero] at h1
    exact h1
  have hQ0 : MvPolynomial.aeval ![u, x + u * y] Q = 0 := by
    by_contra hQ0
    apply hyE
    have hyeq : y = -MvPolynomial.aeval ![u, x + u * y] P / MvPolynomial.aeval ![u, x + u * y] Q := by
      rw [eq_div_iff hQ0]
      linear_combination hPQ
    rw [hyeq]
    exact div_mem (neg_mem (hmemE P)) (hmemE Q)
  have hP0 : MvPolynomial.aeval ![u, x + u * y] P = 0 := by
    rw [hQ0, mul_zero, add_zero] at hPQ
    exact hPQ
  have hinj := (injective_iff_map_eq_zero (MvPolynomial.aeval ![u, x + u * y] :
    MvPolynomial (Fin 2) k →ₐ[k] Ω)).mp hut
  have hPz : P = 0 := hinj P hP0
  have hQz : Q = 0 := hinj Q hQ0
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hcast : ((p - 1 : ℕ) : MvPolynomial (Fin 2) k) = -1 := by
    rw [Nat.cast_sub hp1, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  have hpd : ∀ i : Fin 2, MvPolynomial.pderiv i (A * B ^ (p - 1)) =
      B ^ (p - 2) * (B * MvPolynomial.pderiv i A - A * MvPolynomial.pderiv i B) := by
    intro i
    rw [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, hcast, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have hsplit : B ^ (p - 1) = B ^ (p - 2) * B := by
      rw [← pow_succ]
      congr 1
      have := hp.out.two_le
      omega
    rw [hsplit, show p - 1 - 1 = p - 2 by omega]
    ring
  have hzero : ∀ i : Fin 2, MvPolynomial.pderiv i (A * B ^ (p - 1)) = 0 := by
    intro i
    rw [hpd i]
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [← hP, hPz, mul_zero]
    · simp only [Fin.mk_one]
      rw [← hQ, hQz, mul_zero]
  obtain ⟨H₀, hH₀⟩ :=
    Problem18BertiniRatFuncClosure20261001.exists_pow_char_of_pderiv_eq_zero p (A * B ^ (p - 1)) hzero
  have hfin : w ^ p = (MvPolynomial.aeval ![u, x + u * y] H₀ /
      MvPolynomial.aeval ![u, x + u * y] B) ^ p := by
    rw [div_pow, ← map_pow, ← hH₀, map_mul, map_pow, hAB]
    have hsplit : MvPolynomial.aeval ![u, x + u * y] B ^ p =
        MvPolynomial.aeval ![u, x + u * y] B * MvPolynomial.aeval ![u, x + u * y] B ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hsplit]
    field_simp
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hroot : w = MvPolynomial.aeval ![u, x + u * y] H₀ / MvPolynomial.aeval ![u, x + u * y] B :=
    (frobenius_inj Ω p) hfin
  rw [hroot]
  exact div_mem (hmemE H₀) (hmemE B)

end Insep

section Commute

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The coefficient-level commutation: a `P`-automorphism of an intermediate field `L ⊇ F₀`
fixing `r(u)/q(u)` fixes `r(v)/q(v)`, when the coefficients lie in `F₀`, the field of elements
algebraic over some `K ≤ P`. -/
theorem fixes_twin {P K F₀ : IntermediateField k Ω} {L : IntermediateField P Ω} (hKP : K ≤ P)
    (hF₀ : ∀ a : Ω, a ∈ F₀ ↔ IsAlgebraic K a) (hF₀L : ∀ a ∈ F₀, a ∈ L) {u v : Ω}
    (hu : u ∈ P) (hv : v ∈ P)
    (huT : Transcendental F₀ u) (hvT : Transcendental F₀ v) (r q : Polynomial F₀) (hq : q ≠ 0)
    (g : L ≃ₐ[P] L) (z' w' : L)
    (hz' : (z' : Ω) = Polynomial.aeval u r / Polynomial.aeval u q)
    (hw' : (w' : Ω) = Polynomial.aeval v r / Polynomial.aeval v q)
    (hg : g z' = z') : g w' = w' := by
  classical
  let ι : F₀ →+* L :=
    { toFun := fun c => ⟨c, hF₀L c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hιinj : Function.Injective ι := ι.injective
  -- g maps the image of F₀ into itself
  have hgF₀ : ∀ c : F₀, ((g (ι c) : L) : Ω) ∈ F₀ := by
    intro c
    rw [hF₀]
    obtain ⟨p, hp0, hpc⟩ := (hF₀ c).mp c.2
    refine ⟨p, hp0, ?_⟩
    let pP : Polynomial P := p.map (IntermediateField.inclusion hKP : K →+* P)
    have hcomp : (algebraMap P Ω).comp (IntermediateField.inclusion hKP : K →+* P) =
        algebraMap K Ω := RingHom.ext fun _ => rfl
    have hΩ : ∀ a : Ω, Polynomial.aeval a pP = Polynomial.aeval a p := by
      intro a
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have hL0 : Polynomial.aeval (ι c) pP = 0 := by
      apply Subtype.ext
      change L.val (Polynomial.aeval (ι c) pP) = (0 : Ω)
      rw [← Polynomial.aeval_algHom_apply]
      show Polynomial.aeval (c : Ω) pP = 0
      rw [hΩ]
      exact hpc
    have hg0 : Polynomial.aeval (g (ι c)) pP = 0 := by
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hL0, map_zero]
    have h2 := Polynomial.aeval_algHom_apply (L.val : L →ₐ[P] Ω) (g (ι c)) pP
    rw [hg0, map_zero] at h2
    rw [← hΩ]
    exact h2
  have hlift : ∀ s : Polynomial F₀, ∃ sg : Polynomial F₀,
      sg.map ι = (s.map ι).map (g : L →+* L) := by
    intro s
    have hmem : (s.map ι).map (g : L →+* L) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      refine ⟨⟨_, hgF₀ (s.coeff n)⟩, ?_⟩
      apply Subtype.ext
      rfl
    exact hmem
  obtain ⟨rg, hrg⟩ := hlift r
  obtain ⟨qg, hqg⟩ := hlift q
  have hqg0 : qg ≠ 0 := by
    intro h
    apply hq
    have h1 : (q.map ι).map (g : L →+* L) = 0 := by rw [← hqg, h, Polynomial.map_zero]
    have h2 : q.map ι = 0 :=
      (Polynomial.map_eq_zero_iff (g : L →+* L).injective).mp h1
    exact (Polynomial.map_eq_zero_iff hιinj).mp h2
  -- evaluation in `L` versus in `Ω`
  have hevalΩ : ∀ (s : Polynomial F₀) (a : L), ((Polynomial.eval a (s.map ι) : L) : Ω) =
      Polynomial.aeval (a : Ω) s := by
    intro s a
    have h1 := Polynomial.hom_eval₂ s ι (L.val : L →+* Ω) a
    rw [Polynomial.eval_map]
    rw [Polynomial.aeval_def]
    have hc : (L.val : L →+* Ω).comp ι = algebraMap F₀ Ω := RingHom.ext fun _ => rfl
    rw [hc] at h1
    exact h1
  have hgeval : ∀ (s sg : Polynomial F₀), sg.map ι = (s.map ι).map (g : L →+* L) →
      ∀ a : L, g a = a → g (Polynomial.eval a (s.map ι)) = Polynomial.eval a (sg.map ι) := by
    intro s sg hs a ha
    rw [hs, Polynomial.map_map, Polynomial.eval_map, Polynomial.eval_map]
    have h1 := Polynomial.hom_eval₂ s ι (g : L →+* L) a
    rw [show (g : L →+* L) a = a from ha] at h1
    exact h1
  have huL : u ∈ L := IntermediateField.algebraMap_mem L (⟨u, hu⟩ : P)
  have hvL : v ∈ L := IntermediateField.algebraMap_mem L (⟨v, hv⟩ : P)
  have hgu : g ⟨u, huL⟩ = ⟨u, huL⟩ := g.commutes ⟨u, hu⟩
  have hgv : g ⟨v, hvL⟩ = ⟨v, hvL⟩ := g.commutes ⟨v, hv⟩
  have hqu : Polynomial.aeval u q ≠ 0 := fun h => huT ⟨q, hq, h⟩
  have hqv : Polynomial.aeval v q ≠ 0 := fun h => hvT ⟨q, hq, h⟩
  have hqgu : Polynomial.aeval u qg ≠ 0 := fun h => huT ⟨qg, hqg0, h⟩
  have hqgv : Polynomial.aeval v qg ≠ 0 := fun h => hvT ⟨qg, hqg0, h⟩
  have hz'L : z' = Polynomial.eval ⟨u, huL⟩ (r.map ι) / Polynomial.eval ⟨u, huL⟩ (q.map ι) := by
    apply Subtype.ext
    rw [hz', IntermediateField.coe_div, hevalΩ, hevalΩ]
  have hw'L : w' = Polynomial.eval ⟨v, hvL⟩ (r.map ι) / Polynomial.eval ⟨v, hvL⟩ (q.map ι) := by
    apply Subtype.ext
    rw [hw', IntermediateField.coe_div, hevalΩ, hevalΩ]
  -- the identity at `u`
  have hidu : Polynomial.aeval u rg / Polynomial.aeval u qg =
      Polynomial.aeval u r / Polynomial.aeval u q := by
    have h1 := hg
    rw [hz'L, map_div₀, hgeval r rg hrg _ hgu, hgeval q qg hqg _ hgu] at h1
    have h2 := congrArg (fun a : L => (a : Ω)) h1
    simp only [IntermediateField.coe_div] at h2
    rw [hevalΩ, hevalΩ, hevalΩ, hevalΩ] at h2
    exact h2
  have hpoly : rg * q = r * qg := by
    have h1 : Polynomial.aeval u (rg * q - r * qg) = 0 := by
      rw [map_sub, map_mul, map_mul]
      rw [div_eq_div_iff hqgu hqu] at hidu
      rw [hidu]
      ring
    by_contra h
    exact huT ⟨_, sub_ne_zero.mpr h, h1⟩
  have hidv : Polynomial.aeval v rg / Polynomial.aeval v qg =
      Polynomial.aeval v r / Polynomial.aeval v q := by
    rw [div_eq_div_iff hqgv hqv, ← map_mul, ← map_mul, hpoly]
  rw [hw'L, map_div₀, hgeval r rg hrg _ hgv, hgeval q qg hqg _ hgv]
  apply Subtype.ext
  rw [IntermediateField.coe_div, hevalΩ, hevalΩ, IntermediateField.coe_div, hevalΩ, hevalΩ]
  exact hidv

end Commute

section Core

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem range_pair (a b : Ω) : Set.range ![a, b] = ({a, b} : Set Ω) := by
  ext c
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- Membership in `F(u)` as a `k`-intermediate field. -/
theorem mem_union_of_mem_adjoin {F : IntermediateField k Ω} {u w : Ω}
    (hw : w ∈ IntermediateField.adjoin F ({u} : Set Ω)) :
    w ∈ IntermediateField.adjoin k ((F : Set Ω) ∪ {u}) := by
  have e := IntermediateField.restrictScalars_adjoin k F ({u} : Set Ω)
  have h : w ∈ (IntermediateField.adjoin F ({u} : Set Ω)).restrictScalars k := hw
  rw [e] at h
  exact h

theorem mem_adjoin_of_mem_union {F : IntermediateField k Ω} {u w : Ω}
    (hw : w ∈ IntermediateField.adjoin k ((F : Set Ω) ∪ {u})) :
    w ∈ IntermediateField.adjoin F ({u} : Set Ω) := by
  have e := IntermediateField.restrictScalars_adjoin k F ({u} : Set Ω)
  have h : w ∈ (IntermediateField.adjoin F ({u} : Set Ω)).restrictScalars k := by
    rw [e]
    exact hw
  exact h

/-- `M(v)`: if `M` is a `k`-intermediate field with `v` transcendental over `M` and `k`
algebraically closed, then `k(v)` is algebraically closed in `M(v)` (B2-a over the base `k`). -/
theorem mem_adjoin_v [IsAlgClosed k] (M : IntermediateField k Ω) {v : Ω} (hvM : Transcendental M v)
    {a : Ω} (ha : a ∈ IntermediateField.adjoin k ((M : Set Ω) ∪ {v}))
    (halg : IsAlgebraic (IntermediateField.adjoin k ({v} : Set Ω)) a) :
    a ∈ IntermediateField.adjoin k ({v} : Set Ω) := by
  have hK : ∀ m : M, IsAlgebraic k m → ∃ b : k, algebraMap k M b = m := by
    intro m hm
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic (hm.algHom M.val)
    exact ⟨c, Subtype.ext hc⟩
  exact Problem18BertiniRatFuncClosure20261001.mem_adjoin_of_isAlgebraic M hK hvM
    (mem_adjoin_of_mem_union ha) halg

/-- **B2, separable case.** -/
theorem core_sep [IsAlgClosed k] [IsAlgClosed Ω] (F : IntermediateField k Ω)
    (hF : ∀ a : Ω, IsAlgebraic F a → a ∈ F) {x y u v : Ω} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : AlgebraicIndependent k ![x, y]) (hu : Transcendental F u)
    (hv : Transcendental (IntermediateField.adjoin F ({u} : Set Ω)) v) {z : Ω}
    (hz : z ∈ IntermediateField.adjoin F ({u} : Set Ω))
    (hsep : IsSeparable (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) z) :
    z ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) := by
  classical
  have sub : ∀ {S : Set Ω} {a : Ω}, a ∈ S → a ∈ IntermediateField.adjoin k S :=
    fun h => IntermediateField.subset_adjoin k _ h
  obtain ⟨h4, hvx, hux, hne⟩ := indep_four hx hy hxy hu hv
  have hcard := encard_four hvx hux hne
  have h3 : AlgebraicIndepOn k id ({u, x, y} : Set Ω) :=
    (show (AlgebraicIndependent.matroid k Ω).Indep _ from h4).subset (Set.subset_insert _ _)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu isAlgebraic_zero
  have huv : u ≠ v := fun h => hvx (by rw [← h]; exact Set.mem_insert u _)
  have hvF : Transcendental F v := Transcendental.of_tower_top F hv
  have halgz : IsAlgebraic (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) z :=
    hsep.isIntegral.isAlgebraic
  -- `K₀ = k(x, y)` and `F₀` = its algebraic closure in `Ω`
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : IntermediateField k Ω,
      ∀ a : Ω, a ∈ F₀ ↔ IsAlgebraic (IntermediateField.adjoin k ({x, y} : Set Ω)) a :=
    ⟨(algebraicClosure (IntermediateField.adjoin k ({x, y} : Set Ω)) Ω).restrictScalars k,
      fun a => by rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]⟩
  have hF₀cl : ∀ b : Ω, b ∈ F₀ ↔ b ∈ (AlgebraicIndependent.matroid k Ω).closure {x, y} :=
    fun b => (hF₀ b).trans (mem_matroid_closure_iff _ b).symm
  have hK₀F : IntermediateField.adjoin k ({x, y} : Set Ω) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  have hF₀F : F₀ ≤ F := fun a ha => hF a (isAlgebraic_of_le hK₀F ((hF₀ a).mp ha))
  have hxF₀ : x ∈ F₀ := (hF₀ x).mpr (isAlgebraic_algebraMap
    (⟨x, sub (Set.mem_insert _ _)⟩ : IntermediateField.adjoin k ({x, y} : Set Ω)))
  have hyF₀ : y ∈ F₀ := (hF₀ y).mpr (isAlgebraic_algebraMap
    (⟨y, sub (Set.mem_insert_of_mem _ rfl)⟩ : IntermediateField.adjoin k ({x, y} : Set Ω)))
  have huT : Transcendental F₀ u := fun h => hu (isAlgebraic_of_le hF₀F h)
  have hvT : Transcendental F₀ v := fun h => hvF (isAlgebraic_of_le hF₀F h)
  haveI : Infinite F₀ := Infinite.of_injective (algebraMap k F₀) (algebraMap k F₀).injective
  -- Step A: `z ∈ F₀(u)`
  have hE₀ : IntermediateField.adjoin k ({u, x + u * y} : Set Ω) ≤
      IntermediateField.adjoin k ((F₀ : Set Ω) ∪ {u}) := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact sub (Set.mem_union_right _ rfl)
    · exact add_mem (sub (Set.mem_union_left _ hxF₀))
        (mul_mem (sub (Set.mem_union_right _ rfl)) (sub (Set.mem_union_left _ hyF₀)))
  have hA : ∀ a ∈ F, IsAlgebraic F₀ a → a ∈ F₀ := by
    intro a _ halga
    have h1 : a ∈ (AlgebraicIndependent.matroid k Ω).closure (F₀ : Set Ω) := by
      rw [mem_matroid_closure_iff, IntermediateField.adjoin_self]
      exact halga
    exact (hF₀cl a).mpr (closure_le_of_subset (fun b hb => (hF₀cl b).mp hb) h1)
  have hz0 : z ∈ IntermediateField.adjoin k ((F₀ : Set Ω) ∪ {u}) :=
    mem_adjoin_union_of_isAlgebraic F₀ F hF₀F hA hu (mem_union_of_mem_adjoin hz)
      (isAlgebraic_of_le hE₀ halgz)
  -- Step B: `z = r(u) / q(u)` with coefficients in `F₀`
  obtain ⟨r, q, hzrq⟩ := (IntermediateField.mem_adjoin_simple_iff F₀ z).mp
    (mem_adjoin_of_mem_union hz0)
  by_cases hq0 : Polynomial.aeval u q = 0
  · rw [hzrq, hq0, div_zero]
    exact zero_mem _
  have hq : q ≠ 0 := fun h => hq0 (by rw [h, map_zero])
  -- Step C: the twin `w = r(v) / q(v) = σ z`
  obtain ⟨w, hwdef⟩ : ∃ w : Ω, w = Polynomial.aeval v r / Polynomial.aeval v q := ⟨_, rfl⟩
  have hcomp : (algebraMap F Ω).comp (IntermediateField.inclusion hF₀F : F₀ →+* F) =
      algebraMap F₀ Ω := RingHom.ext fun _ => rfl
  have hmapF : ∀ (a : Ω) (p : Polynomial F₀),
      Polynomial.aeval a (p.map (IntermediateField.inclusion hF₀F : F₀ →+* F)) =
        Polynomial.aeval a p := by
    intro a p
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  obtain ⟨zU, hzUz⟩ : ∃ zU : IntermediateField.adjoin F ({u} : Set Ω), (zU : Ω) = z :=
    ⟨⟨z, hz⟩, rfl⟩
  have hcoe : ∀ p : Polynomial F,
      ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen F u) p :
        IntermediateField.adjoin F ({u} : Set Ω)) : Ω) = Polynomial.aeval u p := fun p =>
    (Polynomial.aeval_algHom_apply (IntermediateField.adjoin F ({u} : Set Ω)).val
      (IntermediateField.AdjoinSimple.gen F u) p).symm
  have hzU : zU = Polynomial.aeval (IntermediateField.AdjoinSimple.gen F u)
        (r.map (IntermediateField.inclusion hF₀F : F₀ →+* F)) /
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen F u)
        (q.map (IntermediateField.inclusion hF₀F : F₀ →+* F)) := by
    apply Subtype.ext
    rw [hzUz, IntermediateField.coe_div, hcoe, hcoe, hmapF, hmapF]
    exact hzrq
  have halgU : IsAlgebraic (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) (zU : Ω) := by
    rw [hzUz]
    exact halgz
  have hsepU : IsSeparable (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) (zU : Ω) := by
    rw [hzUz]
    exact hsep
  have hσz : sigma F hu hvF zU = w := by
    rw [hzU, map_div₀, sigma_aeval, sigma_aeval, hmapF, hmapF, hwdef]
  -- the fields `E`, `E'`, `P`
  have hEU : ∀ c ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω),
      c ∈ IntermediateField.adjoin F ({u} : Set Ω) := by
    intro c hc
    have hle : IntermediateField.adjoin k ({u, x + u * y} : Set Ω) ≤
        (IntermediateField.adjoin F ({u} : Set Ω)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro a ha
      have huU : u ∈ IntermediateField.adjoin F ({u} : Set Ω) :=
        IntermediateField.mem_adjoin_simple_self F u
      have hFU : ∀ b ∈ F, b ∈ IntermediateField.adjoin F ({u} : Set Ω) := fun b hb =>
        IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({u} : Set Ω)) ⟨b, hb⟩
      rcases ha with rfl | rfl
      · exact huU
      · exact add_mem (hFU x hx) (mul_mem huU (hFU y hy))
    exact hle hc
  have htrans := sigma_transfer F hu hvF hx hy hEU zU
  have hwalg : IsAlgebraic (IntermediateField.adjoin k ({v, x + v * y} : Set Ω)) w :=
    by rw [← hσz]; exact htrans.1 halgU
  have hwsep : IsSeparable (IntermediateField.adjoin k ({v, x + v * y} : Set Ω)) w :=
    by rw [← hσz]; exact htrans.2 hsepU
  obtain ⟨P, hP⟩ : ∃ P : IntermediateField k Ω,
      P = IntermediateField.adjoin k ({x, y, u, v} : Set Ω) := ⟨_, rfl⟩
  have hxP : x ∈ P := by rw [hP]; exact sub (Set.mem_insert _ _)
  have hyP : y ∈ P := by rw [hP]; exact sub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have huP : u ∈ P := by
    rw [hP]; exact sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hvP : v ∈ P := by
    rw [hP]
    exact sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hK₀P : IntermediateField.adjoin k ({x, y} : Set Ω) ≤ P := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact hxP
    · exact hyP
  have hEP : IntermediateField.adjoin k ({u, x + u * y} : Set Ω) ≤ P := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact huP
    · exact add_mem hxP (mul_mem huP hyP)
  have hE'P : IntermediateField.adjoin k ({v, x + v * y} : Set Ω) ≤ P := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact hvP
    · exact add_mem hxP (mul_mem hvP hyP)
  -- Step E: Galois descent gives `w ∈ P(z)`
  have hF₀L : ∀ a ∈ F₀, a ∈ algebraicClosure P Ω := fun a ha =>
    mem_algebraicClosure_iff.mpr (isAlgebraic_of_le hK₀P ((hF₀ a).mp ha))
  have hwPz : w ∈ IntermediateField.adjoin P ({z} : Set Ω) :=
    mem_adjoin_of_forall_fixes (isSeparable_of_le hEP hsep) (isSeparable_of_le hE'P hwsep)
      (fun g z' w' hz' hw' hg =>
        fixes_twin hK₀P hF₀ hF₀L huP hvP huT hvT r q hq g z' w' (hz'.trans hzrq)
          (hw'.trans hwdef) hg)
  -- Step F: two applications of B2-a
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField k Ω, M = IntermediateField.adjoin k
      (((IntermediateField.adjoin k ({u, x + u * y} : Set Ω) : IntermediateField k Ω) :
        Set Ω) ∪ {z}) := ⟨_, rfl⟩
  have hEM : ∀ c ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω), c ∈ M :=
    fun c hc => by rw [hMdef]; exact sub (Set.mem_union_left _ hc)
  have hzM : z ∈ M := by rw [hMdef]; exact sub (Set.mem_union_right _ rfl)
  have huM : u ∈ M := hEM u (sub (Set.mem_insert _ _))
  have htM : x + u * y ∈ M := hEM _ (sub (Set.mem_insert_of_mem _ rfl))
  have hMcl : ∀ m ∈ M, m ∈ (AlgebraicIndependent.matroid k Ω).closure {u, x + u * y} := by
    intro m hm
    rw [hMdef] at hm
    refine closure_le_of_subset ?_ (mem_closure_of_mem_adjoin hm)
    intro b hb
    rcases hb with hb | hb
    · exact mem_closure_of_mem_adjoin hb
    · rw [Set.mem_singleton_iff.mp hb]
      exact (mem_matroid_closure_iff _ z).mpr halgz
  have hvM : Transcendental M v := by
    intro halgv
    have h1 : v ∈ (AlgebraicIndependent.matroid k Ω).closure (M : Set Ω) := by
      rw [mem_matroid_closure_iff, IntermediateField.adjoin_self]
      exact halgv
    have h2 : v ∈ (AlgebraicIndependent.matroid k Ω).closure {u, x + u * y} :=
      closure_le_of_subset hMcl h1
    have hsub : ({u, x + u * y} : Set Ω) ⊆
        (AlgebraicIndependent.matroid k Ω).closure {u, x, y} := by
      intro b hb
      rcases hb with rfl | rfl
      · exact subset_matroid_closure _ (Set.mem_insert _ _)
      · refine mem_closure_of_mem_adjoin (add_mem (sub ?_) (mul_mem (sub ?_) (sub ?_)))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
    have h3' : v ∈ (AlgebraicIndependent.matroid k Ω).closure {u, x, y} :=
      closure_le_of_subset hsub h2
    refine false_of_subset_closure (X := ({u, x, y} : Set Ω)) h4 ?_ ?_
    · rw [hcard]
      exact lt_of_le_of_lt (encard_triple_le _ _ _) (by norm_num)
    · intro a ha
      rcases ha with ha | ha
      · rw [ha]
        exact h3'
      · exact subset_matroid_closure _ ha
  have hsT := transcendental_s h4 hcard M hMcl hu0 huv
  haveI : Infinite (IntermediateField.adjoin k ({v} : Set Ω)) :=
    Infinite.of_injective (algebraMap k (IntermediateField.adjoin k ({v} : Set Ω)))
      (algebraMap k (IntermediateField.adjoin k ({v} : Set Ω))).injective
  have hle1 : IntermediateField.adjoin k ({v} : Set Ω) ≤
      IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    exact sub (Set.mem_union_right _ ha)
  -- `T = M(v)(s)` contains `P(z)`
  have hwT : w ∈ IntermediateField.adjoin k
      (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) ∪
        {x + v * y}) := by
    have hMT : ∀ m ∈ M, m ∈ IntermediateField.adjoin k
        (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) ∪
          {x + v * y}) :=
      fun m hm => sub (Set.mem_union_left _ (sub (Set.mem_union_left _ hm)))
    have hvT' : v ∈ IntermediateField.adjoin k
        (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) ∪
          {x + v * y}) :=
      sub (Set.mem_union_left _ (sub (Set.mem_union_right _ rfl)))
    have hsT' : x + v * y ∈ IntermediateField.adjoin k
        (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) ∪
          {x + v * y}) :=
      sub (Set.mem_union_right _ rfl)
    have hyT : y ∈ IntermediateField.adjoin k
        (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) ∪
          {x + v * y}) := by
      have h := div_mem (sub_mem (hMT _ htM) hsT') (sub_mem (hMT _ huM) hvT')
      have hyeq : (x + u * y - (x + v * y)) / (u - v) = y := by
        rw [div_eq_iff (sub_ne_zero.mpr huv)]
        ring
      rwa [hyeq] at h
    have hxT : x ∈ IntermediateField.adjoin k
        (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) : Set Ω) ∪
          {x + v * y}) := by
      have h := sub_mem hsT' (mul_mem hvT' hyT)
      rwa [add_sub_cancel_right] at h
    have hPT : ∀ c ∈ IntermediateField.adjoin k ((P : Set Ω) ∪ {z}),
        c ∈ IntermediateField.adjoin k
          (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) :
            Set Ω) ∪ {x + v * y}) := by
      intro c hc
      have hle : IntermediateField.adjoin k ((P : Set Ω) ∪ {z}) ≤ IntermediateField.adjoin k
          (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) :
            Set Ω) ∪ {x + v * y}) := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        rcases ha with ha | ha
        · have hPle : P ≤ IntermediateField.adjoin k
              (((IntermediateField.adjoin k ((M : Set Ω) ∪ {v}) : IntermediateField k Ω) :
                Set Ω) ∪ {x + v * y}) := by
            rw [hP, IntermediateField.adjoin_le_iff]
            intro b hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact hxT
            · exact hyT
            · exact hMT _ huM
            · exact hvT'
          exact hPle ha
        · rw [Set.mem_singleton_iff.mp ha]
          exact hMT _ hzM
      exact hle hc
    exact hPT w (mem_union_of_mem_adjoin hwPz)
  have hE'le : IntermediateField.adjoin k ({v, x + v * y} : Set Ω) ≤
      IntermediateField.adjoin k
        (((IntermediateField.adjoin k ({v} : Set Ω) : IntermediateField k Ω) : Set Ω) ∪
          {x + v * y}) := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with rfl | rfl
    · exact sub (Set.mem_union_left _ (IntermediateField.mem_adjoin_simple_self k a))
    · exact sub (Set.mem_union_right _ rfl)
  have hA2 : ∀ a ∈ IntermediateField.adjoin k ((M : Set Ω) ∪ {v}),
      IsAlgebraic (IntermediateField.adjoin k ({v} : Set Ω)) a →
        a ∈ IntermediateField.adjoin k ({v} : Set Ω) :=
    fun a ha halga => mem_adjoin_v M hvM ha halga
  have hwE'' := mem_adjoin_union_of_isAlgebraic (IntermediateField.adjoin k ({v} : Set Ω))
    (IntermediateField.adjoin k ((M : Set Ω) ∪ {v})) hle1 hA2 hsT hwT
    (isAlgebraic_of_le hE'le hwalg)
  have hle2 : IntermediateField.adjoin k
      (((IntermediateField.adjoin k ({v} : Set Ω) : IntermediateField k Ω) : Set Ω) ∪
        {x + v * y}) ≤ IntermediateField.adjoin k ({v, x + v * y} : Set Ω) := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with ha | ha
    · have hvle : IntermediateField.adjoin k ({v} : Set Ω) ≤
          IntermediateField.adjoin k ({v, x + v * y} : Set Ω) :=
        IntermediateField.adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr (sub (Set.mem_insert _ _)))
      exact hvle ha
    · rw [Set.mem_singleton_iff.mp ha]
      exact sub (Set.mem_insert_of_mem _ rfl)
  have hwE' : sigma F hu hvF zU ∈ IntermediateField.adjoin k ({v, x + v * y} : Set Ω) := by
    rw [hσz]
    exact hle2 hwE''
  have hfin := sigma_preimage F hu hvF hx hy zU hwE'
  rw [hzUz] at hfin
  exact hfin

/-- **B2 (two-variable Bertini–Noether), `Ω`-form.** Let `k` be algebraically closed, `Ω` an
algebraically closed extension of `k`, `F ≤ Ω` algebraically closed in `Ω`, `x, y ∈ F`
algebraically independent over `k`, `u` transcendental over `F` and `v` transcendental over
`F(u)`. Then `k(u, x + u y)` is algebraically closed in `F(u)`. -/
theorem bertini_core [IsAlgClosed k] [IsAlgClosed Ω] (F : IntermediateField k Ω)
    (hF : ∀ a : Ω, IsAlgebraic F a → a ∈ F) {x y u v : Ω} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : AlgebraicIndependent k ![x, y]) (hu : Transcendental F u)
    (hv : Transcendental (IntermediateField.adjoin F ({u} : Set Ω)) v) {z : Ω}
    (hz : z ∈ IntermediateField.adjoin F ({u} : Set Ω))
    (halg : IsAlgebraic (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) z) :
    z ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) := by
  classical
  have hint : IsIntegral (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) z :=
    halg.isIntegral
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | hp
  · haveI := Fact.mk hp
    haveI : CharP (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) p :=
      charP_of_injective_algebraMap
        (algebraMap k (IntermediateField.adjoin k ({u, x + u * y} : Set Ω))).injective p
    obtain ⟨n, g, hg, hgf⟩ :=
      Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hint) hp.ne_zero
    have hsepn : IsSeparable (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) (z ^ p ^ n) := by
      refine Polynomial.Separable.of_dvd hg (minpoly.dvd _ _ ?_)
      rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]
    have hmain := core_sep F hF hx hy hxy hu hv (pow_mem hz _) hsepn
    obtain ⟨h4, hvx, hux, hne⟩ := indep_four hx hy hxy hu hv
    have h3 : AlgebraicIndepOn k id ({u, x, y} : Set Ω) :=
      (show (AlgebraicIndependent.matroid k Ω).Indep _ from h4).subset (Set.subset_insert _ _)
    have hut := indep_u_t h3 hux hne
    have hyE : y ∉ IntermediateField.adjoin k (Set.range ![u, x + u * y]) := by
      rw [range_pair]
      exact not_mem_adjoin_y h3 hux hne
    have key : ∀ m : ℕ, z ^ p ^ m ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) →
        z ∈ IntermediateField.adjoin k ({u, x + u * y} : Set Ω) := by
      intro m
      induction m with
      | zero =>
        intro h
        simpa using h
      | succ m ih =>
        intro h
        apply ih
        rw [pow_succ, pow_mul] at h
        have h' : (z ^ p ^ m) ^ p ∈ IntermediateField.adjoin k (Set.range ![u, x + u * y]) := by
          rw [range_pair]
          exact h
        have h'' := mem_of_pow_char_mem_adjoin p F hx hy hu hut hyE (pow_mem hz _) h'
        rw [range_pair] at h''
        exact h''
    exact key n hmain
  · subst hp
    haveI : CharZero k := CharP.charP_to_charZero k
    haveI : CharZero (IntermediateField.adjoin k ({u, x + u * y} : Set Ω)) :=
      charZero_of_injective_algebraMap
        (algebraMap k (IntermediateField.adjoin k ({u, x + u * y} : Set Ω))).injective
    exact core_sep F hF hx hy hxy hu hv hz (minpoly.irreducible hint).separable

end Core

section RatFuncForm

/-- Polynomials over `F` evaluate into any intermediate field containing `F` and `u`. -/
theorem aeval_mem_of {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K Ω] [Algebra F Ω]
    (S : IntermediateField K Ω) (hS : ∀ c : F, algebraMap F Ω c ∈ S) {u : Ω} (hu : u ∈ S)
    (r : Polynomial F) : Polynomial.aeval u r ∈ S := by
  refine Polynomial.induction_on r ?_ ?_ ?_
  · intro a
    rw [Polynomial.aeval_C]
    exact hS a
  · intro p q hp hq
    rw [map_add]
    exact add_mem hp hq
  · intro n a h
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact mul_mem h hu

/-- **B2 in `RatFunc` form, relative to an ambient field.** `Ω` is an algebraically closed field
over `RatFunc F` and `v ∈ Ω` is transcendental over `RatFunc F`. -/
theorem bertini_ratFunc_of_ambient {k F Ω : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    [Algebra (RatFunc F) Ω] [IsScalarTower F (RatFunc F) Ω] [IsScalarTower k (RatFunc F) Ω]
    {v : Ω} (hv : Transcendental (RatFunc F) v) {x y : F}
    (hxy : AlgebraicIndependent k ![x, y]) {z : RatFunc F}
    (halg : IsAlgebraic (IntermediateField.adjoin k
      ({RatFunc.X, RatFunc.C x + RatFunc.X * RatFunc.C y} : Set (RatFunc F))) z) :
    z ∈ IntermediateField.adjoin k
      ({RatFunc.X, RatFunc.C x + RatFunc.X * RatFunc.C y} : Set (RatFunc F)) := by
  classical
  let φt : RatFunc F →ₐ[F] Ω := IsScalarTower.toAlgHom F (RatFunc F) Ω
  have hu0 : Transcendental F (φt RatFunc.X) := fun h =>
    RatFunc.transcendental_X ((isAlgebraic_algHom_iff φt φt.toRingHom.injective).mp h)
  obtain ⟨u, hudef⟩ : ∃ u : Ω, u = φt RatFunc.X := ⟨_, rfl⟩
  rw [← hudef] at hu0
  let φ : RatFunc F →ₐ[F] Ω := (IntermediateField.adjoin F ({u} : Set Ω)).val.comp
    (RatFunc.algEquivOfTranscendental u hu0).toAlgHom
  have hφX : φ RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u hu0
  have hφC : ∀ c : F, φ (RatFunc.C c) = algebraMap F Ω c := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact φ.commutes c
  let φk : RatFunc F →ₐ[k] Ω := φ.restrictScalars k
  have hφinj : Function.Injective φk := φk.toRingHom.injective
  -- the image `F'` of `F` in `Ω` and its relative algebraic closure `Fb`
  let F' : IntermediateField k Ω := (IsScalarTower.toAlgHom k F Ω).fieldRange
  have hmemF' : ∀ c : F, algebraMap F Ω c ∈ F' := fun c => ⟨c, rfl⟩
  let ψ : F →+* F' :=
    { toFun := fun c => ⟨algebraMap F Ω c, hmemF' c⟩
      map_one' := Subtype.ext (map_one (algebraMap F Ω))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap F Ω) a b)
      map_zero' := Subtype.ext (map_zero (algebraMap F Ω))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap F Ω) a b) }
  have hψsurj : Function.Surjective ψ := by
    rintro ⟨a, c, rfl⟩
    exact ⟨c, rfl⟩
  let e : F ≃+* F' := RingEquiv.ofBijective ψ ⟨ψ.injective, hψsurj⟩
  have htr : ∀ a : Ω, IsAlgebraic F' a ↔ IsAlgebraic F a := fun a =>
    isAlgebraic_ringHom_iff_of_comp_eq e (RingHom.id Ω) Function.injective_id
      (RingHom.ext fun _ => rfl)
  obtain ⟨Fb, hFbdef⟩ : ∃ Fb : IntermediateField k Ω, ∀ a : Ω, a ∈ Fb ↔ IsAlgebraic F' a :=
    ⟨(algebraicClosure F' Ω).restrictScalars k,
      fun a => by rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]⟩
  have hFbcl : ∀ b : Ω, b ∈ Fb ↔ b ∈ (AlgebraicIndependent.matroid k Ω).closure (F' : Set Ω) := by
    intro b
    rw [hFbdef, mem_matroid_closure_iff, IntermediateField.adjoin_self]
  have hF : ∀ a : Ω, IsAlgebraic Fb a → a ∈ Fb := by
    intro a ha
    have h1 : a ∈ (AlgebraicIndependent.matroid k Ω).closure (Fb : Set Ω) := by
      rw [mem_matroid_closure_iff, IntermediateField.adjoin_self]
      exact ha
    exact (hFbcl a).mpr (closure_le_of_subset (fun b hb => (hFbcl b).mp hb) h1)
  have hu : Transcendental Fb u := by
    intro h
    exact hu0 ((htr u).mp ((hFbdef u).mp (hF u h)))
  have hFb : ∀ c : F, algebraMap F Ω c ∈ Fb := fun c =>
    (hFbdef _).mpr (isAlgebraic_algebraMap (⟨algebraMap F Ω c, hmemF' c⟩ : F'))
  have hxy' : AlgebraicIndependent k ![algebraMap F Ω x, algebraMap F Ω y] := by
    have h := hxy.map' (f := IsScalarTower.toAlgHom k F Ω)
      (IsScalarTower.toAlgHom k F Ω).toRingHom.injective
    convert h using 1
    ext i
    fin_cases i <;> rfl
  -- `v` is transcendental over `Fb(u)`
  have hvG : Transcendental (algebraicClosure (RatFunc F) Ω) v :=
    (Algebra.IsAlgebraic.transcendental_iff (RatFunc F) (algebraicClosure (RatFunc F) Ω)).mp hv
  have hle : (IntermediateField.adjoin Fb ({u} : Set Ω)).restrictScalars k ≤
      (algebraicClosure (RatFunc F) Ω).restrictScalars k := by
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    intro a ha
    rcases ha with ha | ha
    · have h1 : IsAlgebraic F a := (htr a).mp ((hFbdef a).mp ha)
      exact mem_algebraicClosure_iff.mpr (h1.tower_top (RatFunc F))
    · rw [Set.mem_singleton_iff.mp ha, hudef]
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (RatFunc.X : RatFunc F))
  have hv' : Transcendental (IntermediateField.adjoin Fb ({u} : Set Ω)) v := by
    intro h
    have h1 : IsAlgebraic ((IntermediateField.adjoin Fb ({u} : Set Ω)).restrictScalars k) v := h
    exact hvG (isAlgebraic_of_le hle h1)
  -- `φ z ∈ Fb(u)`
  have hz' : φk z ∈ IntermediateField.adjoin Fb ({u} : Set Ω) := by
    have hmem : φ z ∈ IntermediateField.adjoin F ({u} : Set Ω) :=
      ((RatFunc.algEquivOfTranscendental u hu0) z).2
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (φ z)).mp hmem
    have hS : ∀ c : F, algebraMap F Ω c ∈ IntermediateField.adjoin Fb ({u} : Set Ω) := fun c =>
      IntermediateField.algebraMap_mem (IntermediateField.adjoin Fb ({u} : Set Ω))
        (⟨algebraMap F Ω c, hFb c⟩ : Fb)
    have huS : u ∈ IntermediateField.adjoin Fb ({u} : Set Ω) :=
      IntermediateField.mem_adjoin_simple_self Fb u
    show φ z ∈ _
    rw [hrs]
    exact div_mem (aeval_mem_of _ hS huS r) (aeval_mem_of _ hS huS s)
  -- the image of `E`
  have hmapE : (IntermediateField.adjoin k
      ({RatFunc.X, RatFunc.C x + RatFunc.X * RatFunc.C y} : Set (RatFunc F))).map φk =
      IntermediateField.adjoin k ({u, algebraMap F Ω x + u * algebraMap F Ω y} : Set Ω) := by
    rw [IntermediateField.adjoin_map, Set.image_pair]
    have h1 : φk RatFunc.X = u := hφX
    have h2 : φk (RatFunc.C x + RatFunc.X * RatFunc.C y) =
        algebraMap F Ω x + u * algebraMap F Ω y := by
      show φ (RatFunc.C x + RatFunc.X * RatFunc.C y) = _
      rw [map_add, map_mul, hφC, hφC, hφX]
    rw [h1, h2]
  have halg' : IsAlgebraic
      (IntermediateField.adjoin k ({u, algebraMap F Ω x + u * algebraMap F Ω y} : Set Ω))
      (φk z) := by
    rw [← hmapE]
    exact (isAlgebraic_ringHom_iff_of_comp_eq
      (IntermediateField.equivMap (IntermediateField.adjoin k
        ({RatFunc.X, RatFunc.C x + RatFunc.X * RatFunc.C y} : Set (RatFunc F))) φk).toRingEquiv
      (φk : RatFunc F →+* Ω) hφinj (RingHom.ext fun _ => rfl)).mpr halg
  have hcore := bertini_core Fb hF (hFb x) (hFb y) hxy' hu hv' hz' halg'
  rw [← hmapE] at hcore
  obtain ⟨z', hz'E, hφz⟩ := hcore
  rw [← hφinj hφz]
  exact hz'E

/-- **B2 (two-variable Bertini–Noether), `RatFunc` form.** For `k` algebraically closed and
`x, y ∈ F` algebraically independent over `k`, the subfield `E = k(X, x + X y)` of `F(X)` is
algebraically closed in `F(X)`. -/
theorem bertini_two_variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    {x y : F} (hxy : AlgebraicIndependent k ![x, y]) {z : RatFunc F}
    (halg : IsAlgebraic (IntermediateField.adjoin k
      ({RatFunc.X, RatFunc.C x + RatFunc.X * RatFunc.C y} : Set (RatFunc F))) z) :
    z ∈ IntermediateField.adjoin k
      ({RatFunc.X, RatFunc.C x + RatFunc.X * RatFunc.C y} : Set (RatFunc F)) := by
  have hv : Transcendental (RatFunc F)
      (algebraMap (RatFunc (RatFunc F)) (AlgebraicClosure (RatFunc (RatFunc F)))
        (RatFunc.X : RatFunc (RatFunc F))) := by
    intro h
    let f : RatFunc (RatFunc F) →ₐ[RatFunc F] AlgebraicClosure (RatFunc (RatFunc F)) :=
      IsScalarTower.toAlgHom (RatFunc F) (RatFunc (RatFunc F))
        (AlgebraicClosure (RatFunc (RatFunc F)))
    have h' : IsAlgebraic (RatFunc F) (f (RatFunc.X : RatFunc (RatFunc F))) := h
    exact RatFunc.transcendental_X ((isAlgebraic_algHom_iff f f.toRingHom.injective).mp h')
  exact bertini_ratFunc_of_ambient hv hxy halg

end RatFuncForm

end Mathproof.Problem18BertiniTwoVariable20261001
end

-- Module 1227/1686: Mathproof.Meta.Problem18FrobeniusPoleSeparation20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18FrobeniusPoleSeparation20260930

/-- Distinct integral pole orders remain separated after a large power, even with
coefficients whose pole orders lie in a shorter interval. -/
theorem weighted_power_valuation_lt {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {a b s t : K} {d e : ℤ} {n q : Nat}
    (hs : v s = WithZero.exp d) (ht : v t = WithZero.exp e)
    (ha : v a ≤ WithZero.exp (n : ℤ)) (hb : 1 ≤ v b)
    (hde : d < e) (hnq : n < q) :
    v (a*s^q) < v (b*t^q) := by
  have hgap : d+1 ≤ e := by omega
  have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hnq' : (n : ℤ) < q := by exact_mod_cast hnq
  have horder : (n : ℤ)+(q : ℤ)*d < (q : ℤ)*e := by nlinarith
  rw [map_mul,map_mul,map_pow,map_pow,hs,ht]
  calc
    v a * (WithZero.exp d)^q ≤ WithZero.exp (n : ℤ)*(WithZero.exp d)^q :=
      mul_le_mul_of_nonneg_right ha zero_le
    _ = WithZero.exp ((n : ℤ)+(q : ℤ)*d) := by
      rw [← WithZero.exp_nsmul,← WithZero.exp_add,nsmul_eq_mul]
    _ < WithZero.exp ((q : ℤ)*e) := WithZero.exp_lt_exp.mpr horder
    _ = 1*(WithZero.exp e)^q := by rw [one_mul,← WithZero.exp_nsmul,nsmul_eq_mul]
    _ ≤ v b*(WithZero.exp e)^q := mul_le_mul_of_nonneg_right hb zero_le

/-- The algebraic injectivity step in the Frobenius auxiliary-function argument. -/
theorem frobenius_sum_eq_zero_iff {K ι : Type*} [Field K] [Fintype ι]
    (v : Valuation K ℤᵐ⁰) (s a : ι → K) (d : ι → ℤ) {n q : Nat}
    (hs : ∀ i, v (s i) = WithZero.exp (d i)) (hd : Function.Injective d)
    (ha : ∀ i, a i ≠ 0 → 1 ≤ v (a i) ∧ v (a i) ≤ WithZero.exp (n : ℤ))
    (hnq : n < q) :
    (∑ i, a i*(s i)^q) = 0 ↔ ∀ i, a i = 0 := by
  classical
  constructor
  · intro hsum
    by_contra hnot
    push Not at hnot
    let S := Finset.univ.filter fun i => a i ≠ 0
    have hS : S.Nonempty := by obtain ⟨i,hi⟩ := hnot; exact ⟨i,by simp [S,hi]⟩
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image d hS
    have haj : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hvalj : 0 < v (a j*(s j)^q) := by
      rw [map_mul,map_pow,hs]
      exact mul_pos (lt_of_lt_of_le zero_lt_one (ha j haj).1) (pow_pos WithZero.exp_pos _)
    have hstrict : ∀ i ∈ Finset.univ \ {j},
        v (a i*(s i)^q) < v (a j*(s j)^q) := by
      intro i hi
      have hij : i ≠ j := by simpa using (Finset.mem_sdiff.mp hi).2
      by_cases hai : a i = 0
      · simpa only [hai,zero_mul,map_zero] using hvalj
      · have hdi : d i < d j := lt_of_le_of_ne (hmax i (by simp [S,hai]))
          (fun he => hij (hd he))
        exact weighted_power_valuation_lt v (hs i) (hs j) (ha i hai).2 (ha j haj).1 hdi hnq
    have he := v.map_sum_eq_of_lt (Finset.mem_univ j) hstrict
    rw [hsum,map_zero] at he
    exact (ne_of_gt hvalj) he.symm
  · intro h
    simp [h]

open FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- A nonzero function with only one possible pole cannot have a zero there. -/
theorem one_le_valuation_of_single_pole (v : PlaceA k K) (n : Nat)
    (a : RRspace k K (Finsupp.single v (n : ℤ))) (ha : (a : K) ≠ 0) :
    1 ≤ placeValuation k K v a := by
  classical
  by_contra hnot
  have hlt : placeValuation k K v a < 1 := lt_of_not_ge hnot
  have hall : ∀ w, placeValuation k K w a ≤ 1 := by
    intro w
    by_cases hw : w = v
    · subst w; exact hlt.le
    · have h := a.property w
      simpa only [Finsupp.single_eq_of_ne hw,WithZero.exp_zero] using h
  have halg := isAlgebraic_of_placeValuation_le_one k K (a : K) hall
  obtain ⟨c,hc⟩ := FunctionField.IsFullConstantField.algebraic_mem
    (k := k) (K := K) (a : K) halg
  have hc0 : c ≠ 0 := by intro hz; apply ha; simpa [hz] using hc
  have he := placeValuation_algebraMap_eq_one k K v (Units.mk0 c hc0)
  change placeValuation k K v (algebraMap k K c) = 1 at he
  rw [hc,he] at hlt
  exact (lt_irrefl _ hlt)

/-- Frobenius restriction is injective on actual one-pole Riemann--Roch
coefficient spaces whenever the displayed functions have distinct pole orders. -/
theorem rr_frobenius_sum_eq_zero_iff {ι : Type*} [Fintype ι]
    (v : PlaceA k K) (s : ι → K) (d : ι → ℤ) {n q : Nat}
    (a : ι → RRspace k K (Finsupp.single v (n : ℤ)))
    (hs : ∀ i, placeValuation k K v (s i) = WithZero.exp (d i))
    (hd : Function.Injective d) (hnq : n < q) :
    (∑ i, (a i : K)*(s i)^q) = 0 ↔ ∀ i, a i = 0 := by
  classical
  have he := frobenius_sum_eq_zero_iff (placeValuation k K v) s (fun i => (a i : K)) d hs hd
    (fun i hi => ⟨one_le_valuation_of_single_pole k K v n (a i) hi,
      by simpa only [Finsupp.single_eq_same] using (a i).property v⟩) hnq
  rw [he]
  constructor
  · intro h i; exact Subtype.ext (h i)
  · intro h i; exact congrArg Subtype.val (h i)

end Mathproof.Problem18FrobeniusPoleSeparation20260930
end

-- Module 1228/1686: Mathproof.Meta.Problem18RiemannRochPoleBasis20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18RiemannRochPoleBasis20260930
open FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- A degree-one place contributes at most one new function at each pole order. -/
theorem ell_single_succ_le (v : PlaceA k K) (hv : placeDegree k K v = 1) (n : Nat) :
    ell k K (Finsupp.single v ((n+1 : Nat) : ℤ)) ≤
      ell k K (Finsupp.single v (n : ℤ))+1 := by
  have hle : Finsupp.single v (n : ℤ) ≤ Finsupp.single v ((n+1 : Nat) : ℤ) :=
    Finsupp.single_le_single.mpr (by omega)
  have h := finrankRRspaceDiff_single_one_le k K (Finsupp.single v (n : ℤ)) v
  have he := finrankRRspaceDiff_add_ell k K hle
  rw [hv,← Finsupp.single_add] at h
  norm_cast at h
  omega

/-- A genuine basis of each one-pole Riemann--Roch space can be chosen with
pairwise distinct valuations; its existence is proved from the residue dimension. -/
theorem exists_pole_basis_finset (v : PlaceA k K) (hv : placeDegree k K v = 1) (n : Nat) :
    ∃ S : Finset K,
      LinearIndepOn k id (S : Set K) ∧
      Submodule.span k (S : Set K) = RRspace k K (Finsupp.single v (n : ℤ)) ∧
      Set.InjOn (placeValuation k K v) (S : Set K) := by
  classical
  induction n with
  | zero =>
    refine ⟨{1},by simpa only [Finset.coe_singleton] using (LinearIndepOn.singleton (R := k) (v := id) (i := (1 : K)) one_ne_zero),?_,?_⟩
    · simp only [Nat.cast_zero,Finsupp.single_zero,Finset.coe_singleton]
      apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_le.mpr
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        intro w
        simp
      · rw [← ell,ell_zero]
        exact (finrank_span_singleton (show (1 : K) ≠ 0 from one_ne_zero)).ge
    · simpa only [Finset.coe_singleton] using Set.injOn_singleton (placeValuation k K v) (1 : K)
  | succ n ih =>
    obtain ⟨S,hS,hspan,hinj⟩ := ih
    have hle : RRspace k K (Finsupp.single v (n : ℤ)) ≤
        RRspace k K (Finsupp.single v ((n+1 : Nat) : ℤ)) :=
      RRspace_mono k K (Finsupp.single_le_single.mpr (by omega))
    by_cases he : RRspace k K (Finsupp.single v (n : ℤ)) =
        RRspace k K (Finsupp.single v ((n+1 : Nat) : ℤ))
    · exact ⟨S,hS,hspan.trans he,hinj⟩
    · obtain ⟨x,hx,hxn⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle he)
      have hxS : x ∉ S := by
        intro hh
        apply hxn
        rw [← hspan]
        exact Submodule.subset_span hh
      have hxlarge : WithZero.exp (n : ℤ) < placeValuation k K v x := by
        by_contra hnot
        apply hxn
        intro w
        by_cases hw : w = v
        · subst w
          simpa only [Finsupp.single_eq_same] using le_of_not_gt hnot
        · simpa only [Finsupp.single_eq_of_ne hw] using hx w
      have hsmall : ∀ y ∈ S, placeValuation k K v y ≤ WithZero.exp (n : ℤ) := by
        intro y hy
        have hmem : y ∈ RRspace k K (Finsupp.single v (n : ℤ)) := by
          rw [← hspan]
          exact Submodule.subset_span hy
        simpa only [Finsupp.single_eq_same] using hmem v
      have hnew : LinearIndepOn k id ((insert x S : Finset K) : Set K) := by
        rw [Finset.coe_insert]
        exact hS.id_insert (by rwa [hspan])
      refine ⟨insert x S,hnew,?_,?_⟩
      · apply Submodule.eq_of_le_of_finrank_le
        · apply Submodule.span_le.mpr
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · apply hle
            rw [← hspan]
            exact Submodule.subset_span hy
        · rw [finrank_span_finset_eq_card hnew,Finset.card_insert_of_notMem hxS]
          have hsCard : ell k K (Finsupp.single v (n : ℤ)) = S.card := by
            rw [ell,← hspan,finrank_span_finset_eq_card hS]
          have hr := ell_single_succ_le k K v hv n
          rw [hsCard] at hr
          exact hr
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with haX | haS
        · rcases Finset.mem_insert.mp hb with hbX | hbS
          · exact haX.trans hbX.symm
          · have heq : placeValuation k K v x = placeValuation k K v b :=
              (congrArg (placeValuation k K v) haX).symm.trans hab
            exact False.elim ((not_lt_of_ge (hsmall b hbS)) (heq ▸ hxlarge))
        · rcases Finset.mem_insert.mp hb with hbX | hbS
          · have heq : placeValuation k K v x = placeValuation k K v a :=
              (congrArg (placeValuation k K v) hbX).symm.trans hab.symm
            exact False.elim ((not_lt_of_ge (hsmall a haS)) (heq ▸ hxlarge))
          · exact hinj haS hbS hab

end Mathproof.Problem18RiemannRochPoleBasis20260930
end

-- Module 1229/1686: Mathproof.Meta.Problem18RiemannRochFrobenius20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18RiemannRochFrobenius20260930
open FunctionField.Chart
open Mathproof.Problem18FrobeniusPoleSeparation20260930
open Mathproof.Problem18RiemannRochPoleBasis20260930
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

theorem power_single_mem (v : PlaceA k K) {n : Nat} {a : K}
    (ha : a ∈ RRspace k K (Finsupp.single v (n : ℤ))) (t : Nat) :
    a^t ∈ RRspace k K (Finsupp.single v ((t*n : Nat) : ℤ)) := by
  have h := memRRspace.pow_mem k K ha t
  change memRRspace k K (Finsupp.single v ((t*n : Nat) : ℤ)) (a^t)
  simpa only [Finsupp.smul_single,Nat.cast_mul,nsmul_eq_mul] using h

theorem mul_single_mem (v : PlaceA k K) {n m : Nat} {a b : K}
    (ha : a ∈ RRspace k K (Finsupp.single v (n : ℤ)))
    (hb : b ∈ RRspace k K (Finsupp.single v (m : ℤ))) :
    a*b ∈ RRspace k K (Finsupp.single v ((n+m : Nat) : ℤ)) := by
  have h := memRRspace.mul_mem k K ha hb
  change memRRspace k K (Finsupp.single v ((n+m : Nat) : ℤ)) (a*b)
  simpa only [← Finsupp.single_add,Nat.cast_add] using h

/-- Pole-basis Frobenius injectivity for the basis constructed from actual RR spaces. -/
theorem pole_basis_power_sum_eq_zero_iff (v : PlaceA k K) (S : Finset K)
    (hS : LinearIndepOn k id (S : Set K))
    (hinj : Set.InjOn (placeValuation k K v) (S : Set K)) {n q : Nat}
    (a : S → RRspace k K (Finsupp.single v (n : ℤ))) (hnq : n < q) :
    (∑ i : S, (a i : K)*(i : K)^q) = 0 ↔ ∀ i, a i = 0 := by
  classical
  have hli : LinearIndependent k (fun i : S => (i : K)) := hS
  let u (i : S) : Kˣ := Units.mk0 (i : K) (hli.ne_zero i)
  let d (i : S) : ℤ := -(principalDivisorA k K (Additive.ofMul (u i))) v
  have hs : ∀ i : S, placeValuation k K v (i : K) = WithZero.exp (d i) := by
    intro i
    exact placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul (u i)) v
  have hd : Function.Injective d := by
    intro i j hij
    apply Subtype.ext
    apply hinj i.property j.property
    rw [hs i,hs j,hij]
  exact rr_frobenius_sum_eq_zero_iff k K v (fun i : S => (i : K)) d a hs hd hnq

/-- Actual Bombieri auxiliary-function construction. The finite group argument
handles Frobenius semilinearity without assuming it is linear over the full constant field. -/
theorem exists_frobenius_auxiliary [Fintype k] (p : Nat) [Fact p.Prime] [CharP K p]
    (v : PlaceA k K) (hv : placeDegree k K v = 1) (m n r q : Nat)
    (hsmall : p^r*n < q)
    (hdim : ell k K (Finsupp.single v ((p^r*n+m : Nat) : ℤ)) <
      ell k K (Finsupp.single v (n : ℤ))*ell k K (Finsupp.single v (m : ℤ))) :
    ∃ S : Finset K, ∃ a : S → RRspace k K (Finsupp.single v (n : ℤ)),
      LinearIndepOn k id (S : Set K) ∧
      Submodule.span k (S : Set K) = RRspace k K (Finsupp.single v (m : ℤ)) ∧
      (∑ i : S, (a i : K)^(p^r)*(i : K)) = 0 ∧
      (∑ i : S, (a i : K)^(p^r)*(i : K)^q) ≠ 0 ∧
      (∑ i : S, (a i : K)^(p^r)*(i : K)^q) ∈
        RRspace k K (Finsupp.single v ((p^r*n+q*m : Nat) : ℤ)) := by
  classical
  obtain ⟨S,hS,hspan,hinj⟩ := exists_pole_basis_finset k K v hv m
  let A := S → RRspace k K (Finsupp.single v (n : ℤ))
  let B := RRspace k K (Finsupp.single v ((p^r*n+m : Nat) : ℤ))
  have hs_mem (i : S) : (i : K) ∈ RRspace k K (Finsupp.single v (m : ℤ)) := by
    rw [← hspan]
    exact Submodule.subset_span i.property
  let diagonal : A →+ B :=
    { toFun := fun a => ⟨∑ i : S, (a i : K)^(p^r)*(i : K), by
        apply Submodule.sum_mem
        intro i hi
        exact mul_single_mem k K v (power_single_mem k K v (a i).property (p^r)) (hs_mem i)⟩
      map_zero' := by
        apply Subtype.ext
        change (∑ i : S, (0 : K)^(p^r)*(i : K)) = 0
        have ht : p^r ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
        simp only [zero_pow ht,zero_mul,Finset.sum_const_zero]
      map_add' := by
        intro a b
        apply Subtype.ext
        change (∑ i : S, ((a i : K)+(b i : K))^(p^r)*(i : K)) =
          (∑ i : S, (a i : K)^(p^r)*(i : K))+(∑ i : S, (b i : K)^(p^r)*(i : K))
        simp only [add_pow_char_pow,add_mul,Finset.sum_add_distrib] }
  letI : Finite A := Finite.of_equiv _ (Module.finBasis k A).equivFun.symm.toEquiv
  letI : Finite B := Finite.of_equiv _ (Module.finBasis k B).equivFun.symm.toEquiv
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  have hScard : Fintype.card S = ell k K (Finsupp.single v (m : ℤ)) := by
    rw [Fintype.card_coe,ell,← hspan,finrank_span_finset_eq_card hS]
  have hcard : Fintype.card B < Fintype.card A := by
    rw [Module.card_eq_pow_finrank (K := k) (V := B),Module.card_eq_pow_finrank (K := k) (V := A)]
    apply Nat.pow_lt_pow_right Fintype.one_lt_card
    change ell k K (Finsupp.single v ((p^r*n+m : Nat) : ℤ)) < _
    dsimp only [A]
    rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,hScard]
    simpa only [ell,nsmul_eq_mul,Nat.cast_id,mul_comm] using hdim
  have hni : ¬Function.Injective diagonal := by
    intro hi
    exact (not_le_of_gt hcard) (Fintype.card_le_of_injective diagonal hi)
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨a,ha,ha0⟩ := hni
  have hdiag : (∑ i : S, (a i : K)^(p^r)*(i : K)) = 0 := congrArg Subtype.val ha
  let ap (i : S) : RRspace k K (Finsupp.single v ((p^r*n : Nat) : ℤ)) :=
    ⟨(a i : K)^(p^r),power_single_mem k K v (a i).property (p^r)⟩
  have hgraph : (∑ i : S, (a i : K)^(p^r)*(i : K)^q) ≠ 0 := by
    intro hz
    have hap := (pole_basis_power_sum_eq_zero_iff k K v S hS hinj ap hsmall).mp hz
    apply ha0
    funext i
    apply Subtype.ext
    exact eq_zero_of_pow_eq_zero (congrArg Subtype.val (hap i))
  refine ⟨S,a,hS,hspan,hdiag,hgraph,?_⟩
  apply Submodule.sum_mem
  intro i hi
  exact mul_single_mem k K v (power_single_mem k K v (a i).property (p^r))
    (power_single_mem k K v (hs_mem i) q)

end Mathproof.Problem18RiemannRochFrobenius20260930
end

-- Module 1238/1686: Mathproof.Meta.Problem18ModelPlaceEquiv20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Intrinsic places containing an actual Dedekind model, with a proved prime correspondence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ModelPlaceEquiv20260930
open FunctionField IsDedekindDomain Problem18PlaceRestriction20260930
variable (k S L : Type*) [Field k] [CommRing S] [IsDedekindDomain S] [Field L]
  [Algebra k S] [Algebra k L] [Algebra S L] [IsScalarTower k S L] [IsFractionRing S L]

/-- The intrinsic place attached to an actual height-one prime of the model. -/
def modelPlace (q : HeightOneSpectrum S) : Place k L :=
  placeOfValuation k L (q.valuation L) fun c => by
    have h := q.valuation_le_one (K:=L) (algebraMap k S c)
    change q.valuation L (algebraMap S L (algebraMap k S c))≤1 at h
    rwa [← IsScalarTower.algebraMap_apply k S L] at h

/-- Model elements really belong to the constructed place. -/
theorem modelPlace_contains (q : HeightOneSpectrum S) (s : S) :
    algebraMap S L s ∈ (modelPlace k S L q).toValuationSubring := q.valuation_le_one s

/-- Distinct model primes give distinct intrinsic places. -/
theorem modelPlace_injective : Function.Injective (modelPlace k S L) := by
  intro p q h
  apply HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K:=L)
  rw [Valuation.isEquiv_iff_valuationSubring]
  exact congrArg Place.toValuationSubring h

/-- A nontrivial valuation containing the whole model has a nonzero centre. -/
theorem center_ne_bot (V : ValuationSubring L) (hV : V≠⊤)
    (hS : ∀ s : S, algebraMap S L s∈V) : Place.centerIdeal V hS≠⊥ := by
  intro hz
  apply hV
  apply top_unique
  intro x hx
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective S x
  have hb0 : b≠0 := nonZeroDivisors.ne_zero hb
  have hbnot : (⟨algebraMap S L b,hS b⟩:V) ∉ IsLocalRing.maximalIdeal V := by
    change b∉Place.centerIdeal V hS
    rw [hz]
    exact hb0
  have hunit : IsUnit (⟨algebraMap S L b,hS b⟩:V) := by
    simpa only [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_not] using hbnot
  have hval := (V.valuation_eq_one_iff (⟨algebraMap S L b,hS b⟩:V)).mp hunit
  have hinv : (algebraMap S L b)⁻¹∈V := by
    rw [← V.valuation_le_one_iff,map_inv₀,hval,inv_one]
  simpa only [div_eq_mul_inv] using V.mul_mem _ _ (hS a) hinv

/-- Every actual place containing the model is obtained from its actual centre. -/
theorem modelPlace_surjective_onto :
    Function.Surjective (fun q : HeightOneSpectrum S =>
      (⟨modelPlace k S L q,modelPlace_contains k S L q⟩ :
        {Q : Place k L // ∀ s : S, algebraMap S L s∈Q.toValuationSubring})) := by
  rintro ⟨Q,hQ⟩
  let q := Place.center Q.toValuationSubring hQ (center_ne_bot S L _ Q.ne_top hQ)
  refine ⟨q,Subtype.ext (Place.ext ?_)⟩
  change (q.valuation L).valuationSubring=Q.toValuationSubring
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Place.valuationSubringAtPrime_center _ Q.ne_top hQ _

/-- The full correspondence uses the literal primes and literal valuation-subring places. -/
def modelPlaceEquiv : HeightOneSpectrum S ≃
    {Q : Place k L // ∀ s : S, algebraMap S L s∈Q.toValuationSubring} :=
  Equiv.ofBijective (fun q => ⟨modelPlace k S L q,modelPlace_contains k S L q⟩)
    ⟨fun _ _ h => modelPlace_injective k S L (congrArg Subtype.val h),
      modelPlace_surjective_onto k S L⟩

end Mathproof.Problem18ModelPlaceEquiv20260930
end
end

-- Module 1239/1686: Mathproof.Meta.Problem18ConstantLocalOrder20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The actual local order after a finite separable extension of constants. -/
noncomputable section
namespace Mathproof.Problem18ConstantLocalOrder20260930
open Module IntermediateField
open Problem18ConstantFieldDegree20260930
open scoped TensorProduct nonZeroDivisors

variable (k A E L : Type*) [Field k] [CommRing A] [Field E] [Field L]
  [Algebra k A] [Algebra k E] [Algebra k L] [Algebra A L] [Algebra E L]
  [IsScalarTower k A L] [IsScalarTower k E L]

/-- Multiplication of local coefficients by enlarged constants. -/
def localTensorMap : A ⊗[k] E →ₐ[A] L :=
  AlgHom.liftEquiv k A E L (IsScalarTower.toAlgHom k E L)

/-- The concrete local constant-extension order inside the common field. -/
def constantOrder : Subalgebra A L := (localTensorMap k A E L).range

theorem constants_mem_order (c : E) : algebraMap E L c ∈ constantOrder k A E L := by
  refine ⟨1 ⊗ₜ[k] c, ?_⟩
  simp [localTensorMap, Algebra.smul_def]

variable [FiniteDimensional k E] [Algebra.IsSeparable k E]

/-- The local order is finite over the original local ring. -/
theorem constantOrder_finite : Module.Finite A (constantOrder k A E L) :=
  Module.Finite.of_surjective (localTensorMap k A E L).rangeRestrict.toLinearMap
    (localTensorMap k A E L).rangeRestrict_surjective

/-- Separability of constants proves unramifiedness of the constructed order. -/
theorem constantOrder_unramified : Algebra.FormallyUnramified A (constantOrder k A E L) := by
  letI : Algebra.FormallyUnramified k E := Algebra.FormallyUnramified.of_isSeparable k E
  exact Algebra.FormallyUnramified.of_surjective (localTensorMap k A E L).rangeRestrict
    (localTensorMap k A E L).rangeRestrict_surjective

/-- Actual normality: the local constant-extension order is a Dedekind domain. -/
theorem constantOrder_dedekind [IsDedekindDomain A] :
    IsDedekindDomain (constantOrder k A E L) := by
  letI := constantOrder_finite k A E L
  letI := constantOrder_unramified k A E L
  exact isDedekindDomain.of_formallyUnramified A (constantOrder k A E L)

/-- Every prime of this actual local order has ramification index one. -/
theorem constantOrder_ramificationIdx (q : Ideal (constantOrder k A E L)) [q.IsPrime] :
    q.ramificationIdx A = 1 := by
  letI := constantOrder_finite k A E L
  letI := constantOrder_unramified k A E L
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  [Algebra F L] [IsScalarTower A F L]

/-- This local order has the actual constant compositum as its fraction field. -/
theorem constantOrder_fractionRing (hgen : constantCompositum F E L = ⊤) :
    IsFractionRing (constantOrder k A E L) L := by
  let S := constantOrder k A E L
  let f : FractionRing S →ₐ[S] L :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId S L) Subtype.val_injective
  have hs (s : S) : (s : L) ∈ f.toRingHom.fieldRange := by
    refine ⟨algebraMap S (FractionRing S) s, ?_⟩
    exact f.commutes s
  have ha (a : A) : algebraMap A L a ∈ f.toRingHom.fieldRange :=
    hs (algebraMap A S a)
  have hF (x : F) : algebraMap F L x ∈ f.toRingHom.fieldRange := by
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
    rw [map_div₀, ← IsScalarTower.algebraMap_apply A F L,
      ← IsScalarTower.algebraMap_apply A F L]
    exact f.toRingHom.fieldRange.div_mem (ha a) (ha b)
  let M : IntermediateField F L :=
    { __ := f.toRingHom.fieldRange
      algebraMap_mem' := hF }
  have hM : M = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨c,rfl⟩
    exact hs ⟨algebraMap E L c,constants_mem_order k A E L c⟩
  have hrange : f.toRingHom.fieldRange = ⊤ := congrArg IntermediateField.toSubfield hM
  have hsurj := RingHom.fieldRange_eq_top_iff.mp hrange
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective f ⟨f.injective,hsurj⟩)

end Mathproof.Problem18ConstantLocalOrder20260930
end
end

-- Module 1240/1686: Mathproof.Meta.Problem18ConstantResidueSplitting20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Residue splitting for the actual local constant-extension order. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Mathproof.Problem18ConstantResidueSplitting20260930
open Module Polynomial
open Problem18ConstantLocalOrder20260930
open scoped TensorProduct

/-- Inside any common overfield, finite fields of dividing degrees are nested. -/
theorem finite_field_image_contained (k R E M : Type*)
    [Field k] [Field R] [Field E] [Field M]
    [Algebra k R] [Algebra k E] [Algebra k M]
    [Algebra R M] [Algebra E M]
    [IsScalarTower k R M] [IsScalarTower k E M] [Finite E]
    (h : finrank k R ∣ finrank k E) (r : R) :
    algebraMap R M r ∈ (algebraMap E M).range := by
  obtain ⟨a⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h
  have hs := Normal.splits (inferInstance : Normal k E) (a r)
  rw [minpoly.algHom_eq a a.injective] at hs
  have hi : IsIntegral k r := (isIntegral_algHom_iff a a.injective).mp (Algebra.IsIntegral.isIntegral (a r))
  apply hs.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hi))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k E M]
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]

variable (k A E L : Type*) [Field k] [CommRing A] [Field E] [Field L]
  [Algebra k A] [Algebra k E] [Algebra k L] [Algebra A L] [Algebra E L]
  [IsScalarTower k A L] [IsScalarTower k E L]

/-- The actual inclusion of enlarged constants into the tensor-image order. -/
def constantsToOrder : E →+* constantOrder k A E L :=
  (algebraMap E L).codRestrict (constantOrder k A E L).toSubring
    (constants_mem_order k A E L)

/-- Every quotient of the order is generated by its old-ring and constant images. -/
theorem order_image_mem_constants {M : Type*} [CommRing M]
    (ψ : constantOrder k A E L →+* M)
    (hA : ∀ a : A, ψ (algebraMap A (constantOrder k A E L) a) ∈
      (ψ.comp (constantsToOrder k A E L)).range)
    (s : constantOrder k A E L) :
    ψ s ∈ (ψ.comp (constantsToOrder k A E L)).range := by
  obtain ⟨t,rfl⟩ := (localTensorMap k A E L).rangeRestrict_surjective s
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact (ψ.comp (constantsToOrder k A E L)).range.zero_mem
  | tmul a e =>
    have he : ψ (constantsToOrder k A E L e) ∈
        (ψ.comp (constantsToOrder k A E L)).range := ⟨e,rfl⟩
    have ht : (localTensorMap k A E L).rangeRestrict (a ⊗ₜ[k] e) =
        algebraMap A (constantOrder k A E L) a * constantsToOrder k A E L e := by
      apply Subtype.ext
      change localTensorMap k A E L (a ⊗ₜ[k] e) = algebraMap A L a * algebraMap E L e
      simp [localTensorMap, Algebra.smul_def]
    rw [ht, map_mul]
    exact (ψ.comp (constantsToOrder k A E L)).range.mul_mem (hA a) he
  | add t u ht hu =>
    rw [map_add, map_add]
    exact (ψ.comp (constantsToOrder k A E L)).range.add_mem ht hu

/-- If the old residue field is contained in constants, the full residue field is constants. -/
theorem constants_residue_surjective {M : Type*} [CommRing M]
    (ψ : constantOrder k A E L →+* M) (hψ : Function.Surjective ψ)
    (hA : ∀ a : A, ψ (algebraMap A (constantOrder k A E L) a) ∈
      (ψ.comp (constantsToOrder k A E L)).range) :
    Function.Surjective (ψ.comp (constantsToOrder k A E L)) := by
  intro m
  obtain ⟨s,rfl⟩ := hψ m
  exact order_image_mem_constants k A E L ψ hA s

/-- A maximal residue of the actual constant order equals the enlarged constants
whenever its old residue degree divides the constant-extension degree. -/
theorem quotient_constants_surjective [Finite E]
    (q : Ideal (constantOrder k A E L)) [q.IsMaximal]
    (h : finrank k (A ⧸ q.comap (algebraMap A (constantOrder k A E L))) ∣ finrank k E) :
    Function.Surjective ((Ideal.Quotient.mk q).comp (constantsToOrder k A E L)) := by
  let S := constantOrder k A E L
  let p := q.comap (algebraMap A S)
  letI := constantOrder_finite k A E L
  letI : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) q
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  letI : Algebra E S := (constantsToOrder k A E L).toAlgebra
  letI : IsScalarTower k E S := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply k E L c
  letI : IsScalarTower k (A ⧸ p) (S ⧸ q) := IsScalarTower.of_algebraMap_eq fun c => by
    change Ideal.Quotient.mk q (algebraMap k S c) =
      Ideal.Quotient.mk q (algebraMap A S (algebraMap k A c))
    rw [← IsScalarTower.algebraMap_apply k A S]
  apply constants_residue_surjective k A E L (Ideal.Quotient.mk q)
    Ideal.Quotient.mk_surjective
  intro a
  exact finite_field_image_contained k (A ⧸ p) E (S ⧸ q) h (Ideal.Quotient.mk p a)

end Mathproof.Problem18ConstantResidueSplitting20260930
end
end

-- Module 1241/1686: Mathproof.Meta.Problem18ConstantPrimeCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact prime multiplicity in the actual local constant-extension order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18ConstantPrimeCount20260930
open Module IntermediateField
open Problem18ConstantLocalOrder20260930 Problem18ConstantResidueSplitting20260930
  Problem18ConstantFieldDegree20260930
variable (k A F E L : Type*) [Field k] [CommRing A] [IsDedekindDomain A]
  [Field F] [Field E] [Field L] [Finite E]
  [Algebra k A] [Algebra k F] [Algebra k E] [Algebra k L]
  [Algebra A F] [Algebra A L] [Algebra F L] [Algebra E L]
  [IsScalarTower k A F] [IsScalarTower k A L] [IsScalarTower k F L]
  [IsScalarTower k E L] [IsScalarTower A F L] [IsFractionRing A F]
  [FunctionField.IsFullConstantField k F]

/-- The constructed order has the full constant-extension rank. -/
theorem constantOrder_finrank (hgen : constantCompositum F E L=⊤) :
    finrank A (constantOrder k A E L)=finrank k E := by
  letI := constantOrder_fractionRing k A E L F hgen
  rw [← IsFractionRing.finrank_eq A F (constantOrder k A E L) L]
  have h := full_constant_extension_degree k F E L
  rw [hgen,IntermediateField.finrank_top'] at h
  exact h

/-- The split residue degree is the constant degree, multiplied by the old inertia factor. -/
theorem residue_inertia_degree (p : Ideal A) [p.IsMaximal] [FiniteDimensional k (A ⧸ p)]
    (q : Ideal (constantOrder k A E L)) [q.IsPrime] [q.LiesOver p]
    (hdegree : finrank k (A ⧸ p) ∣ finrank k E) :
    finrank k (A ⧸ p)*q.inertiaDeg A=finrank k E := by
  let S := constantOrder k A E L
  letI := constantOrder_finite k A E L
  letI : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) q (by
    change (q.under A).IsMaximal
    rw [← q.over_def p]
    infer_instance)
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  letI : Algebra E S := (constantsToOrder k A E L).toAlgebra
  letI : IsScalarTower k E S := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply k E L c
  letI : IsScalarTower k (A ⧸ p) (S ⧸ q) := IsScalarTower.of_algebraMap_eq fun c => by
    change Ideal.Quotient.mk q (algebraMap k S c)=
      Ideal.Quotient.mk q (algebraMap A S (algebraMap k A c))
    rw [← IsScalarTower.algebraMap_apply k A S]
  have hs : Function.Surjective (algebraMap E (S ⧸ q)) := by
    apply quotient_constants_surjective k A E L q
    change finrank k (A ⧸ q.under A) ∣ finrank k E
    rw [← q.over_def p]
    exact hdegree
  let e : E ≃ₐ[k] S ⧸ q := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k E (S ⧸ q))
    ⟨(algebraMap E (S ⧸ q)).injective,hs⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q,finrank_mul_finrank]
  exact e.toLinearEquiv.finrank_eq.symm

include F in
/-- A degree-d place splits into exactly d primes when the enlarged constants contain its residue. -/
theorem constant_primesOver_card (hgen : constantCompositum F E L=⊤)
    (p : Ideal A) [p.IsMaximal] [FiniteDimensional k (A ⧸ p)]
    (hdegree : finrank k (A ⧸ p) ∣ finrank k E) :
    Nat.card (p.primesOver (constantOrder k A E L))=finrank k (A ⧸ p) := by
  classical
  let S := constantOrder k A E L
  letI := constantOrder_finite k A E L
  letI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr (by
    intro a b h
    apply IsFractionRing.injective A F
    apply (algebraMap F L).injective
    simpa only [← IsScalarTower.algebraMap_apply A F L,
      IsScalarTower.algebraMap_apply A S L] using congrArg (algebraMap S L) h)
  letI : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p S
  have hram (q : p.primesOver S) : q.val.ramificationIdx A=1 := constantOrder_ramificationIdx k A E L q.val
  simp only [hram,one_mul] at hsum
  rw [constantOrder_finrank k A F E L hgen] at hsum
  have hm := congrArg (fun n => finrank k (A ⧸ p)*n) hsum
  rw [Finset.mul_sum] at hm
  simp only [residue_inertia_degree k A E L p _ hdegree,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at hm
  have hpos : 0<finrank k E := finrank_pos
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right hpos hm

end Mathproof.Problem18ConstantPrimeCount20260930
end
end

-- Module 1242/1686: Mathproof.Meta.Problem18RationalPlaceConstantExtension20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Rational places after an actual finite extension of constants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RationalPlaceConstantExtension20260930
open Module FunctionField IsDedekindDomain
open Problem18ConstantLocalOrder20260930 Problem18ConstantResidueSplitting20260930
open Problem18PlaceRestriction20260930 Problem18PlaceExtension20260930
open Problem18RationalPlaceDescent20260930 Problem18ConstantFieldDegree20260930

/-- Localizing an actual split residue produces a rational intrinsic place. -/
theorem degree_one_of_split_residue
    (E S L : Type*) [Field E] [CommRing S] [IsDomain S] [IsDedekindDomain S] [Field L]
    [Algebra E S] [Algebra E L] [Algebra S L] [IsScalarTower E S L] [IsFractionRing S L]
    (q : HeightOneSpectrum S) (Q : Place E L)
    (hQ : Q.toValuationSubring = (q.valuation L).valuationSubring)
    (hs : Function.Surjective ((Ideal.Quotient.mk q.asIdeal).comp (algebraMap E S))) :
    Q.degree = 1 := by
  let V := HeightOneSpectrum.valuationSubringAtPrime L q
  let j : S →+* Q.toValuationSubring := (algebraMap S L).codRestrict _ fun s => by
    rw [hQ]
    exact q.valuation_le_one s
  letI : Algebra S Q.toValuationSubring := j.toAlgebra
  letI : IsScalarTower E S Q.toValuationSubring := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply E S L c
  let e : V ≃ₐ[S] Q.toValuationSubring :=
    { __ := RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
        ((HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring q).trans hQ.symm))
      commutes' := fun _ => rfl }
  letI : IsLocalization.AtPrime Q.toValuationSubring q.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl e
  let f := IsLocalization.AtPrime.equivQuotMaximalIdeal q.asIdeal Q.toValuationSubring
  apply (degree_one_iff_surjective Q).mpr
  intro y
  obtain ⟨z,rfl⟩ := f.surjective y
  obtain ⟨c,rfl⟩ := hs z
  refine ⟨c,?_⟩
  change algebraMap E Q.residueField c =
    Ideal.Quotient.mk _ (algebraMap S Q.toValuationSubring (algebraMap E S c))
  rw [← IsScalarTower.algebraMap_apply E S Q.toValuationSubring]
  rfl

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L] [Finite E]
  [FiniteDimensional F L]

end Mathproof.Problem18RationalPlaceConstantExtension20260930
end
end

-- Module 1249/1686: Mathproof.Meta.Problem18BoundedPlaceFiniteness20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Bounded-degree places are finite, directly from the proved Riemann--Roch theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BoundedPlaceFiniteness20260930
open FunctionField FunctionField.Chart Module
open scoped Polynomial RatFunc WithZero
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- The canonical degree follows from the actual Riemann--Roch identity. -/
theorem canonical_degree {W : DivisorA k K} (hW : IsCanonical k K W) :
    deg k K W = 2*(genus k K : ℤ)-2 := by
  have h0 := riemann_roch k K hW 0
  have h1 := riemann_roch k K hW W
  rw [ell_zero, deg_zero, sub_zero] at h0
  rw [sub_self, ell_zero] at h1
  omega

/-- The usual exact dimension in degree greater than 2g−2, with canonical existence proved. -/
theorem ell_eq_of_large_degree (D : DivisorA k K)
    (hD : 2*(genus k K : ℤ)-2 < deg k K D) :
    (ell k K D : ℤ) = deg k K D+1-genus k K := by
  obtain ⟨W,hW⟩ := exists_isCanonical k K
  have hneg : deg k K (W-D) < 0 := by rw [deg_sub, canonical_degree k K hW]; omega
  have h := riemann_roch k K hW D
  rw [RRspace_neg_deg_ell k K hneg] at h
  simpa using h

/-- Intersecting actual Riemann--Roch spaces corresponds to the divisor infimum. -/
theorem RRspace_inf (D E : DivisorA k K) :
    RRspace k K (D ⊓ E) = RRspace k K D ⊓ RRspace k K E := by
  ext f
  constructor
  · intro hf
    exact ⟨RRspace_mono k K inf_le_left hf, RRspace_mono k K inf_le_right hf⟩
  · rintro ⟨hD,hE⟩ v
    change placeValuation k K v f ≤ WithZero.exp (min (D v) (E v))
    rcases le_total (D v) (E v) with h | h
    · rw [min_eq_left h]; exact hD v
    · rw [min_eq_right h]; exact hE v

/-- A single uniform Riemann--Roch space separates all places of bounded degree. -/
theorem bounded_place_subspaces_injective (r : Nat) (D : DivisorA k K)
    (hD : 2*(genus k K : ℤ)-2+2*r < deg k K D) :
    Function.Injective (fun P : {P : PlaceA k K // placeDegree k K P ≤ r} =>
      RRspace k K (D-Finsupp.single P.val 1)) := by
  classical
  intro P Q heq
  change RRspace k K (D-Finsupp.single P.val 1) =
    RRspace k K (D-Finsupp.single Q.val 1) at heq
  apply Subtype.ext
  by_contra hPQ
  have hdiv : (D-Finsupp.single P.val 1) ⊓ (D-Finsupp.single Q.val 1) =
      D-Finsupp.single P.val 1-Finsupp.single Q.val 1 := by
    ext v
    by_cases hp : v=P.val
    · subst v; simp [Finsupp.single_apply,hPQ] <;> omega
    · by_cases hq : v=Q.val
      · subst v; simp [Finsupp.single_apply,hPQ,Ne.symm hPQ] <;> omega
      · simp [Finsupp.single_apply,hp,hq]
  have hinter : RRspace k K (D-Finsupp.single P.val 1-Finsupp.single Q.val 1) =
      RRspace k K (D-Finsupp.single P.val 1) := by
    rw [← hdiv, RRspace_inf, ← heq, inf_idem]
  have hp : (placeDegree k K P.val : ℤ) ≤ r := by exact_mod_cast P.property
  have hq : (placeDegree k K Q.val : ℤ) ≤ r := by exact_mod_cast Q.property
  have hp0 : (0 : ℤ) < placeDegree k K Q.val := by exact_mod_cast placeDegree_pos k K Q.val
  have ha := ell_eq_of_large_degree k K (D-Finsupp.single P.val 1) (by
    rw [deg_sub, deg_single]; omega)
  have hb := ell_eq_of_large_degree k K (D-Finsupp.single P.val 1-Finsupp.single Q.val 1) (by
    rw [deg_sub, deg_sub, deg_single, deg_single]; omega)
  have he := congrArg (fun U : Submodule k K => finrank k U) hinter
  change ell k K (D-Finsupp.single P.val 1-Finsupp.single Q.val 1) =
    ell k K (D-Finsupp.single P.val 1) at he
  rw [deg_sub, deg_single] at ha
  rw [deg_sub, deg_sub, deg_single, deg_single, he] at hb
  omega

/-- There are finitely many places of bounded degree over finite full constants. -/
theorem finite_chart_places_degree_le [Finite k] (r : Nat) :
    {P : PlaceA k K | placeDegree k K P ≤ r}.Finite := by
  classical
  let D : DivisorA k K := (2*genus k K+2*r+1) • polarDivisor k K (XK k K)
  have hn : (1 : ℤ) ≤ finrank k⟮X⟯ K := by exact_mod_cast finrank_pos (R:=k⟮X⟯) (M:=K)
  have hD : 2*(genus k K : ℤ)-2+2*r < deg k K D := by
    dsimp [D]
    rw [deg_nsmul,deg_polarX_eq_finrank]
    push_cast
    nlinarith
  let W := RRspace k K D
  letI : Finite W := Finite.of_equiv _ (Module.finBasis k W).equivFun.toEquiv.symm
  let ψ : {P : PlaceA k K // placeDegree k K P ≤ r} → Set W :=
    fun P => {f | (f : K) ∈ RRspace k K (D-Finsupp.single P.val 1)}
  have hinj : Function.Injective ψ := by
    intro P Q h
    apply bounded_place_subspaces_injective k K r D hD
    ext f
    have hle (v : PlaceA k K) : RRspace k K (D-Finsupp.single v 1) ≤ W := by
      apply RRspace_mono k K
      intro w
      have hs : (0 : ℤ) ≤ Finsupp.single v 1 w := by simp only [Finsupp.single_apply]; split_ifs <;> norm_num
      simp only [Finsupp.sub_apply]
      omega
    by_cases hf : f ∈ W
    · exact Iff.of_eq (congrArg (fun s : Set W => (⟨f,hf⟩ : W) ∈ s) h)
    · have hp : f ∉ RRspace k K (D-Finsupp.single P.val 1) := fun hp => hf (hle P hp)
      have hq : f ∉ RRspace k K (D-Finsupp.single Q.val 1) := fun hq => hf (hle Q hq)
      simp only [hp,hq]
  letI : Finite ↥{P : PlaceA k K | placeDegree k K P ≤ r} := Finite.of_injective ψ hinj
  exact Set.toFinite _

end Mathproof.Problem18BoundedPlaceFiniteness20260930
end
end

-- Module 1250/1686: Mathproof.Meta.Problem18DivisorClassFiniteness20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finiteness of the genuine degree-zero divisor class group, from Riemann--Roch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18DivisorClassFiniteness20260930
open FunctionField FunctionField.Chart Module Problem18BoundedPlaceFiniteness20260930
open scoped Polynomial RatFunc WithZero
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- An effective divisor's individual weighted coefficient is at most its degree. -/
theorem coefficient_weight_le_degree {D : DivisorA k K} (hD : IsEffective k K D)
    (P : PlaceA k K) : D P * placeDegree k K P ≤ deg k K D := by
  classical
  have h : Finsupp.single P (D P) ≤ D := by
    intro Q
    by_cases hQP : Q=P
    · subst Q; simp
    · simpa [Finsupp.single_apply,hQP] using hD Q
  simpa only [deg_single] using deg_mono k K h

/-- Only finitely many effective divisors have bounded degree. -/
theorem finite_effective_degree_le [Finite k] (n : Nat) :
    {D : DivisorA k K | IsEffective k K D ∧ deg k K D ≤ n}.Finite := by
  classical
  let S := {P : PlaceA k K // placeDegree k K P ≤ n}
  let T := {D : DivisorA k K // IsEffective k K D ∧ deg k K D ≤ n}
  letI : Finite S := (finite_chart_places_degree_le k K n).to_subtype
  have hcoeff (D : T) (P : PlaceA k K) : (D.val P) ∈ Set.Icc (0 : ℤ) n := by
    have h := (coefficient_weight_le_degree k K D.property.1 P).trans D.property.2
    have hp : (1 : ℤ) ≤ placeDegree k K P := by exact_mod_cast placeDegree_pos k K P
    exact ⟨D.property.1 P,by nlinarith [D.property.1 P]⟩
  have hzero (D : T) (P : PlaceA k K) (hp : ¬ placeDegree k K P ≤ n) : D.val P = 0 := by
    have h := (coefficient_weight_le_degree k K D.property.1 P).trans D.property.2
    have hp' : (n : ℤ) < placeDegree k K P := by exact_mod_cast Nat.lt_of_not_ge hp
    have hn := D.property.1 P
    by_contra hne
    have hd : 1 ≤ D.val P := by omega
    nlinarith
  let φ : T → (S → Set.Icc (0 : ℤ) n) := fun D P => ⟨D.val P.val,hcoeff D P.val⟩
  have hinj : Function.Injective φ := by
    intro D E h
    apply Subtype.ext
    ext P
    by_cases hp : placeDegree k K P ≤ n
    · exact congrArg Subtype.val (congrFun h ⟨P,hp⟩)
    · rw [hzero D P hp,hzero E P hp]
  letI : Finite ↥{D : DivisorA k K | IsEffective k K D ∧ deg k K D ≤ n} :=
    Finite.of_injective φ hinj
  exact Set.toFinite _

/-- The genuine divisor degree homomorphism. -/
def divisorDegree : DivisorA k K →+ ℤ where
  toFun := deg k K
  map_zero' := deg_zero k K
  map_add' := deg_add k K

/-- Divisor classes are the actual quotient by principal divisors. -/
abbrev DivisorClasses := DivisorA k K ⧸ (principalDivisorA k K).range

def divisorClass : DivisorA k K →+ DivisorClasses k K :=
  QuotientAddGroup.mk' (principalDivisorA k K).range

/-- The product formula makes degree well-defined on divisor classes. -/
def classDegree : DivisorClasses k K →+ ℤ :=
  QuotientAddGroup.lift (principalDivisorA k K).range (divisorDegree k K) (by
    rintro D ⟨f,rfl⟩
    exact deg_principalDivisorA_eq_zero k K f.toMul)

@[simp] theorem classDegree_divisorClass (D : DivisorA k K) :
    classDegree k K (divisorClass k K D) = deg k K D := rfl

@[simp] theorem divisorClass_principal (f : Kˣ) :
    divisorClass k K (principalDivisorA k K (Additive.ofMul f)) = 0 := by
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul f,rfl⟩

/-- Riemann's inequality gives an actual effective representative in every sufficiently large degree. -/
theorem exists_effective_representative (D : DivisorA k K)
    (hD : (genus k K : ℤ) ≤ deg k K D) :
    ∃ A : DivisorA k K, IsEffective k K A ∧ deg k K A = deg k K D ∧
      divisorClass k K A = divisorClass k K D := by
  classical
  have hdim : (1 : ℤ) ≤ ell k K D := by have h := riemann_ineq k K D; omega
  have hbot : RRspace k K D ≠ ⊥ := by
    intro h
    change (1 : ℤ) ≤ finrank k (RRspace k K D) at hdim
    rw [h,finrank_bot] at hdim
    norm_num at hdim
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let u := Units.mk0 f hf0
  let A := D+principalDivisorA k K (Additive.ofMul u)
  refine ⟨A,?_,?_,?_⟩
  · intro P
    have hv := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul u) P
    have h := hf P
    change placeValuation k K P f ≤ WithZero.exp (D P) at h
    change placeValuation k K P f = _ at hv
    rw [hv] at h
    have ht := WithZero.exp_le_exp.mp h
    change 0 ≤ D P+principalDivisorA k K (Additive.ofMul u) P
    omega
  · dsimp [A]
    rw [deg_add,deg_principalDivisorA_eq_zero,add_zero]
  · dsimp [A]
    rw [map_add,divisorClass_principal,add_zero]

/-- The actual degree-zero divisor class group is finite. -/
theorem finite_degree_zero_classes [Finite k] : Finite (classDegree k K).ker := by
  classical
  let B := (genus k K) • polarDivisor k K (XK k K)
  have hn : (1 : ℤ) ≤ finrank k⟮X⟯ K := by exact_mod_cast finrank_pos (R:=k⟮X⟯) (M:=K)
  have hB : (genus k K : ℤ) ≤ deg k K B := by
    dsimp [B]
    rw [deg_nsmul,deg_polarX_eq_finrank]
    nlinarith [Int.natCast_nonneg (genus k K)]
  let n := (deg k K B).toNat
  have hncast : (n : ℤ) = deg k K B := Int.toNat_of_nonneg (by omega)
  let T := {A : DivisorA k K // IsEffective k K A ∧ deg k K A = deg k K B}
  letI : Finite T := (show Set.Finite {A : DivisorA k K | IsEffective k K A ∧ deg k K A = deg k K B} from
      (finite_effective_degree_le k K n).subset (by
    intro A hA
    exact ⟨hA.1,by rw [hA.2,hncast]⟩)).to_subtype
  have hker (A : T) : divisorClass k K (A.val-B) ∈ (classDegree k K).ker := by
    rw [AddMonoidHom.mem_ker,classDegree_divisorClass,deg_sub,A.property.2,sub_self]
  let φ : T → (classDegree k K).ker := fun A => ⟨_,hker A⟩
  apply Finite.of_surjective φ
  rintro ⟨c,hc⟩
  obtain ⟨D,rfl⟩ := QuotientAddGroup.mk'_surjective (principalDivisorA k K).range c
  have hD : deg k K D = 0 := hc
  obtain ⟨A,hA,hdeg,hclass⟩ := exists_effective_representative k K (D+B) (by
    rw [deg_add,hD,zero_add]; exact hB)
  have hdeg' : deg k K A = deg k K B := by simpa only [deg_add,hD,zero_add] using hdeg
  refine ⟨⟨A,hA,hdeg'⟩,Subtype.ext ?_⟩
  change divisorClass k K (A-B) = divisorClass k K D
  rw [map_sub,hclass,map_add,add_sub_cancel_right]

end Mathproof.Problem18DivisorClassFiniteness20260930
end
end

-- Module 1251/1686: Mathproof.Meta.Problem18EffectiveDivisorClassCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact counts of actual effective divisors in a fixed divisor class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18EffectiveDivisorClassCount20260930
open FunctionField FunctionField.Chart Module Problem18DivisorClassFiniteness20260930
open scoped Polynomial RatFunc WithZero LinearAlgebra.Projectivization
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- Equal principal divisors mean the two functions differ by an actual nonzero constant. -/
theorem principal_eq_iff_constant_mul (u v : Kˣ) :
    principalDivisorA k K (Additive.ofMul u) = principalDivisorA k K (Additive.ofMul v) ↔
      ∃ c : kˣ, Units.map (algebraMap k K) c * v = u := by
  constructor
  · intro h
    have hz : principalDivisorA k K (Additive.ofMul (u/v)) = 0 := by
      change principalDivisorA k K (Additive.ofMul u-Additive.ofMul v) = 0
      rw [map_sub,h,sub_self]
    have halg : IsAlgebraic k ((u/v : Kˣ) : K) := by
      apply isAlgebraic_of_placeValuation_le_one k K
      intro P
      have hv := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul (u/v)) P
      simp only [toMul_ofMul,hz,Finsupp.zero_apply,neg_zero,WithZero.exp_zero] at hv
      exact hv.le
    obtain ⟨c,hc⟩ := FunctionField.IsFullConstantField.algebraic_mem ((u/v : Kˣ) : K) halg
    have hc0 : c ≠ 0 := by
      intro hc0
      exact (u/v).ne_zero (hc.trans (by rw [hc0,map_zero]))
    refine ⟨Units.mk0 c hc0,?_⟩
    apply Units.ext
    change algebraMap k K c * (v : K) = (u : K)
    rw [Units.val_div_eq_div_val] at hc
    exact ((div_eq_iff v.ne_zero).mp hc).symm
  · rintro ⟨c,rfl⟩
    rw [ofMul_mul,map_add,principalDivisorA_algebraMap,zero_add]

/-- The literal effective divisors representing the class of D. -/
def EffectiveClass (D : DivisorA k K) :=
  {A : DivisorA k K // IsEffective k K A ∧ divisorClass k K A = divisorClass k K D}

/-- A nonzero Riemann--Roch vector as an actual unit of the function field. -/
def rrUnit (D : DivisorA k K) (f : {f : RRspace k K D // f ≠ 0}) : Kˣ :=
  Units.mk0 (f.val : K) (fun h => f.property (Subtype.ext h))

/-- A nonzero section determines the actual effective divisor D+(f). -/
def sectionDivisor (D : DivisorA k K) (f : {f : RRspace k K D // f ≠ 0}) :
    EffectiveClass k K D :=
  ⟨D+principalDivisorA k K (Additive.ofMul (rrUnit k K D f)),by
    constructor
    · intro P
      have h := f.val.property P
      change placeValuation k K P (f.val : K) ≤ WithZero.exp (D P) at h
      have hv := placeValuation_eq_exp_neg_principalDivisor k K
        (Additive.ofMul (rrUnit k K D f)) P
      change placeValuation k K P (f.val : K) = _ at hv
      rw [hv] at h
      have hh := WithZero.exp_le_exp.mp h
      change 0 ≤ D P+principalDivisorA k K (Additive.ofMul (rrUnit k K D f)) P
      omega
    · rw [map_add,divisorClass_principal,add_zero]⟩

/-- Scalar multiples determine the same divisor; the scalar is proved nonzero. -/
theorem sectionDivisor_smul (D : DivisorA k K)
    (f g : {f : RRspace k K D // f ≠ 0}) (c : k) (h : f.val = c • g.val) :
    sectionDivisor k K D f = sectionDivisor k K D g := by
  have hc0 : c ≠ 0 := by intro hc; rw [hc,zero_smul] at h; exact f.property h
  have hu : Units.map (algebraMap k K) (Units.mk0 c hc0) * rrUnit k K D g = rrUnit k K D f := by
    apply Units.ext
    have he := congrArg (fun x : RRspace k K D => (x : K)) h
    change (f.val : K) = c • (g.val : K) at he
    rw [Algebra.smul_def] at he
    exact he.symm
  apply Subtype.ext
  change D+principalDivisorA k K (Additive.ofMul (rrUnit k K D f)) =
    D+principalDivisorA k K (Additive.ofMul (rrUnit k K D g))
  rw [(principal_eq_iff_constant_mul k K _ _).mpr ⟨Units.mk0 c hc0,hu⟩]

/-- The actual projective linear-system map. -/
def projectiveDivisor (D : DivisorA k K) : ℙ k (RRspace k K D) → EffectiveClass k K D :=
  Projectivization.lift (sectionDivisor k K D) (sectionDivisor_smul k K D)

/-- The projective linear-system map is injective, using full constants. -/
theorem projectiveDivisor_injective (D : DivisorA k K) :
    Function.Injective (projectiveDivisor k K D) := by
  intro v w
  induction v using Projectivization.ind with
  | h f hf =>
    induction w using Projectivization.ind with
    | h g hg =>
      intro he
      have hd := congrArg Subtype.val he
      change D+principalDivisorA k K (Additive.ofMul (rrUnit k K D ⟨f,hf⟩)) =
        D+principalDivisorA k K (Additive.ofMul (rrUnit k K D ⟨g,hg⟩)) at hd
      obtain ⟨c,hc⟩ := (principal_eq_iff_constant_mul k K _ _).mp (add_left_cancel hd)
      apply (Projectivization.mk_eq_mk_iff k f g hf hg).mpr
      refine ⟨c,Subtype.ext ?_⟩
      change (c : k) • (g : K) = (f : K)
      rw [Algebra.smul_def]
      exact congrArg Units.val hc

/-- Every effective representative is the divisor of an actual nonzero section. -/
theorem projectiveDivisor_surjective (D : DivisorA k K) :
    Function.Surjective (projectiveDivisor k K D) := by
  intro A
  have hc : divisorClass k K D = divisorClass k K A.val := A.property.2.symm
  obtain ⟨z,⟨u,rfl⟩,hu⟩ := (QuotientAddGroup.mk'_eq_mk' (principalDivisorA k K).range).mp hc
  let f : RRspace k K D := ⟨(u.toMul : K),by
    intro P
    change placeValuation k K P (u.toMul : K) ≤ WithZero.exp (D P)
    rw [placeValuation_eq_exp_neg_principalDivisor k K u P]
    apply WithZero.exp_le_exp.mpr
    have hp := A.property.1 P
    rw [← hu] at hp
    change 0 ≤ D P+principalDivisorA k K u P at hp
    omega⟩
  have hf : f ≠ 0 := by
    intro h
    exact u.toMul.ne_zero (congrArg (fun x : RRspace k K D => (x : K)) h)
  refine ⟨Projectivization.mk k f hf,Subtype.ext ?_⟩
  change D+principalDivisorA k K (Additive.ofMul (rrUnit k K D ⟨f,hf⟩)) = A.val
  have he : rrUnit k K D ⟨f,hf⟩ = u.toMul := by ext; rfl
  rw [he]
  exact hu

/-- The complete projective linear-system equivalence. -/
def projectiveDivisorEquiv (D : DivisorA k K) :
    ℙ k (RRspace k K D) ≃ EffectiveClass k K D :=
  Equiv.ofBijective (projectiveDivisor k K D)
    ⟨projectiveDivisor_injective k K D,projectiveDivisor_surjective k K D⟩

/-- Exact cardinality of a divisor class's effective representatives, without division. -/
theorem effective_class_card [Finite k] (D : DivisorA k K) :
    Nat.card (EffectiveClass k K D)*(Nat.card k-1)+1 = (Nat.card k)^(ell k K D) := by
  let W := RRspace k K D
  letI : Finite W := Finite.of_equiv _ (Module.finBasis k W).equivFun.toEquiv.symm
  have h := Projectivization.card' k W
  rw [Nat.card_congr (projectiveDivisorEquiv k K D)] at h
  have hc : Nat.card W = (Nat.card k)^(ell k K D) := by
    rw [Nat.card_congr (Module.finBasis k W).equivFun.toEquiv]
    simp only [Nat.card_fun,Nat.card_fin]
    rfl
  exact h.symm.trans hc

end Mathproof.Problem18EffectiveDivisorClassCount20260930
end
end

-- Module 1252/1686: Mathproof.Meta.Problem18EffectiveDivisorDegreeCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The exact large-degree effective-divisor count, with actual divisor-class fibers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18EffectiveDivisorDegreeCount20260930
open FunctionField FunctionField.Chart Module Problem18DivisorClassFiniteness20260930
  Problem18EffectiveDivisorClassCount20260930 Problem18BoundedPlaceFiniteness20260930
open scoped Polynomial RatFunc WithZero
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

abbrev DegreeClasses (D : DivisorA k K) :=
  {c : DivisorClasses k K // classDegree k K c = deg k K D}

/-- A nonempty degree fiber is a torsor for the actual degree-zero class group. -/
def degreeClassEquiv (D : DivisorA k K) : DegreeClasses k K D ≃ (classDegree k K).ker where
  toFun c := ⟨c.val-divisorClass k K D,by
    rw [AddMonoidHom.mem_ker,map_sub,classDegree_divisorClass,c.property,sub_self]⟩
  invFun c := ⟨c.val+divisorClass k K D,by
    rw [map_add,classDegree_divisorClass,show classDegree k K c.val=0 from c.property,zero_add]⟩
  left_inv c := Subtype.ext (sub_add_cancel _ _)
  right_inv c := Subtype.ext (add_sub_cancel_right _ _)

/-- A representative selected from the genuine quotient, not an assumed class model. -/
def classRepresentative (D : DivisorA k K) (c : DegreeClasses k K D) : DivisorA k K :=
  (QuotientAddGroup.mk'_surjective (principalDivisorA k K).range c.val).choose

@[simp] theorem classRepresentative_class (D : DivisorA k K) (c : DegreeClasses k K D) :
    divisorClass k K (classRepresentative k K D c) = c.val :=
  (QuotientAddGroup.mk'_surjective (principalDivisorA k K).range c.val).choose_spec

@[simp] theorem classRepresentative_degree (D : DivisorA k K) (c : DegreeClasses k K D) :
    deg k K (classRepresentative k K D c) = deg k K D := by
  rw [← classDegree_divisorClass,classRepresentative_class,c.property]

abbrev EffectiveDegree (D : DivisorA k K) :=
  {A : DivisorA k K // IsEffective k K A ∧ deg k K A = deg k K D}

def effectiveFiberMap (D : DivisorA k K) :
    (Σ c : DegreeClasses k K D, EffectiveClass k K (classRepresentative k K D c)) →
      EffectiveDegree k K D := fun ⟨c,A⟩ => ⟨A.val,A.property.1,by
        have h := congrArg (classDegree k K) A.property.2
        simpa only [classDegree_divisorClass,classRepresentative_degree] using h⟩

/-- Actual effective divisors split into the genuine divisor-class fibers. -/
theorem effectiveFiberMap_bijective (D : DivisorA k K) :
    Function.Bijective (effectiveFiberMap k K D) := by
  constructor
  · rintro ⟨c,A⟩ ⟨d,B⟩ h
    have hab : A.val=B.val := congrArg Subtype.val h
    have hcd : c=d := Subtype.ext (by
      rw [← classRepresentative_class k K D c,← A.property.2,hab,B.property.2,
        classRepresentative_class])
    subst d
    have hAB : A=B := Subtype.ext hab
    subst B
    rfl
  · intro A
    let c : DegreeClasses k K D := ⟨divisorClass k K A.val,A.property.2⟩
    refine ⟨⟨c,⟨A.val,A.property.1,?_⟩⟩,rfl⟩
    exact (classRepresentative_class k K D c).symm

/-- The exact coefficient formula that yields rationality of the divisor zeta series. -/
theorem effective_degree_card [Finite k] (D : DivisorA k K)
    (hD : 2*(genus k K : ℤ)-2 < deg k K D) :
    Nat.card (EffectiveDegree k K D)*(Nat.card k-1)+Nat.card (classDegree k K).ker =
      Nat.card (classDegree k K).ker*(Nat.card k)^((deg k K D+1-genus k K).toNat) := by
  classical
  letI : Finite (classDegree k K).ker := finite_degree_zero_classes k K
  letI : Finite (DegreeClasses k K D) := Finite.of_equiv _ (degreeClassEquiv k K D).symm
  letI : Fintype (DegreeClasses k K D) := Fintype.ofFinite _
  letI (c : DegreeClasses k K D) : Finite (EffectiveClass k K (classRepresentative k K D c)) := by
    let W := RRspace k K (classRepresentative k K D c)
    letI : Finite W := Finite.of_equiv _ (Module.finBasis k W).equivFun.toEquiv.symm
    exact Finite.of_equiv _ (projectiveDivisorEquiv k K (classRepresentative k K D c))
  have hc := Nat.card_congr (Equiv.ofBijective _ (effectiveFiberMap_bijective k K D))
  rw [Nat.card_sigma] at hc
  have hd := Nat.card_congr (degreeClassEquiv k K D)
  have hf (c : DegreeClasses k K D) :
      Nat.card (EffectiveClass k K (classRepresentative k K D c))*(Nat.card k-1)+1 =
        (Nat.card k)^((deg k K D+1-genus k K).toNat) := by
    have he := ell_eq_of_large_degree k K (classRepresentative k K D c) (by
      rw [classRepresentative_degree]; exact hD)
    rw [classRepresentative_degree] at he
    have hn : ell k K (classRepresentative k K D c) = (deg k K D+1-genus k K).toNat := by omega
    simpa only [hn] using effective_class_card k K (classRepresentative k K D c)
  rw [← hc,← hd]
  simp only [Nat.card_eq_fintype_card]
  rw [Finset.sum_mul]
  have hs := congrArg (fun f : DegreeClasses k K D → Nat => ∑ c, f c) (funext hf)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using hs

end Mathproof.Problem18EffectiveDivisorDegreeCount20260930
end
end

-- Module 1259/1686: Mathproof.Meta.Problem18EulerLocalSeries20260930
/-
Clean-room rewrite (2026-10-04); no third-party code.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Geometric local Euler factors `(1 - z X^e)⁻¹` as formal power series, their logarithmic
derivative, and a coefficient comparison principle for logarithmic derivatives. -/

namespace Mathproof.Problem18EulerLocalSeries20260930
open PowerSeries
open scoped PowerSeries
section Local
variable {R : Type*} [CommRing R]

/-- The geometric local factor `(1 - z X^e)⁻¹`. -/
noncomputable def localEuler (e : Nat) (z : R) : PowerSeries R :=
  PowerSeries.subst (PowerSeries.X ^ e)
    (PowerSeries.rescale z (PowerSeries.mk 1))

@[simp]
theorem coeff_localEuler (z : R) {e n : Nat} (he : e ≠ 0) :
    PowerSeries.coeff n (localEuler e z) =
      if e ∣ n then z ^ (n / e) else 0 := by
  rw [localEuler, PowerSeries.coeff_subst_X_pow he]
  simp [PowerSeries.coeff_rescale]

theorem localEuler_mul_one_sub (z : R) {e : Nat} (he : e ≠ 0) :
    localEuler e z *
      (1 - PowerSeries.C z * PowerSeries.X ^ e) = 1 := by
  have hepos : 0 < e := Nat.pos_of_ne_zero he
  ext n
  rw [mul_sub, mul_one, map_sub,
    show localEuler e z * (PowerSeries.C z * PowerSeries.X ^ e) =
      PowerSeries.C z * (localEuler e z * PowerSeries.X ^ e) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', coeff_localEuler z he,
    PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.mpr hepos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hn)]
    by_cases hle : e ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + e := ⟨n - e, by omega⟩
      rw [if_pos hle, Nat.add_sub_cancel, coeff_localEuler z he, Nat.add_div_right _ hepos]
      by_cases hd : e ∣ m
      · rw [if_pos ((Nat.dvd_add_self_right).mpr hd), if_pos hd]
        ring
      · rw [if_neg (fun h => hd ((Nat.dvd_add_self_right).mp h)), if_neg hd]
        ring
    · have hnd : ¬ e ∣ n := fun h => hle (Nat.le_of_dvd hn h)
      rw [if_neg hnd, if_neg hle]
      ring

theorem X_mul_derivativeFun_localEuler (z : R) {e : Nat} (he : e ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (R := R) (localEuler e z) =
      PowerSeries.C (e : R) * localEuler e z * (localEuler e z - 1) := by
  set L := localEuler e z with hLdef
  set D := PowerSeries.derivative (R := R)
  set u : PowerSeries R := 1 - PowerSeries.C z * PowerSeries.X ^ e with hudef
  have h1 : L * u = 1 := localEuler_mul_one_sub z he
  have h2 : L * D u + u * D L = 0 := by
    have := congrArg D h1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h3 : PowerSeries.X * D u = -(PowerSeries.C z * PowerSeries.C (e : R) * PowerSeries.X ^ e) := by
    have hXe : PowerSeries.X * (PowerSeries.X : PowerSeries R) ^ (e - 1) = PowerSeries.X ^ e := by
      rw [← pow_succ']
      congr 1
      omega
    have hDu : D u = -(PowerSeries.C z * ((e : PowerSeries R) * PowerSeries.X ^ (e - 1))) := by
      simp only [hudef, D, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_pow, PowerSeries.derivative_X,
        smul_eq_mul, mul_zero, add_zero, zero_sub, mul_one]
    rw [hDu, show ((e : PowerSeries R)) = PowerSeries.C (e : R) by simp]
    linear_combination (-(PowerSeries.C z * PowerSeries.C (e : R))) * hXe
  linear_combination (-(PowerSeries.X * D L) - PowerSeries.C (e : R) * L) * h1 +
    (L * PowerSeries.X) * h2 - L ^ 2 * h3

end Local
section Recurrence
variable {R : Type*} [CommSemiring R]

/-- If `X F' = F G` and `F` has constant term one, the `(m+1)`-st coefficient of `G` is
determined by lower coefficients. -/
private theorem coeff_succ_relation {F G : R⟦X⟧}
    (h : X * PowerSeries.derivative (R := R) F = F * G) (h0 : coeff 0 F = 1) (m : Nat) :
    coeff (m + 1) F * (m + 1) =
      (∑ k ∈ Finset.range (m + 1), coeff (k + 1) F * coeff (m + 1 - (k + 1)) G) +
        coeff (m + 1) G := by
  have hc := congrArg (coeff (m + 1)) h
  rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G),
    Finset.sum_range_succ', h0, one_mul, Nat.sub_zero] at hc
  exact hc

theorem coeff_logDerivative_eq_of_coeff_eq_up_to
    [IsLeftCancelAdd R] {L A B C : R⟦X⟧} {N : Nat}
    (hLB : X * PowerSeries.derivative (R := R) L = L * B)
    (hAC : X * PowerSeries.derivative (R := R) A = A * C)
    (hB0 : constantCoeff B = 0) (hC0 : constantCoeff C = 0)
    (hL0 : coeff 0 L = 1)
    (hcoeff : ∀ j, j ≤ N → coeff j L = coeff j A)
    {n : Nat} (hnN : n ≤ N) :
    coeff n B = coeff n C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hB0, hC0]
    · have hA0 : coeff 0 A = 1 := (hcoeff 0 (Nat.zero_le _)) ▸ hL0
      have kL := coeff_succ_relation hLB hL0 m
      have kA := coeff_succ_relation hAC hA0 m
      have hsum :
          (∑ k ∈ Finset.range (m + 1), coeff (k + 1) L * coeff (m + 1 - (k + 1)) B) =
            ∑ k ∈ Finset.range (m + 1), coeff (k + 1) A * coeff (m + 1 - (k + 1)) C := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < m + 1 := Finset.mem_range.mp hk
        rw [hcoeff (k + 1) (by omega), ih (m + 1 - (k + 1)) (by omega) (by omega)]
      rw [hcoeff (m + 1) hnN, kA, hsum] at kL
      exact (add_left_cancel kL).symm

end Recurrence
end Mathproof.Problem18EulerLocalSeries20260930
end

-- Module 1311/1686: Mathproof.Meta.Problem18P34Subfield20261003Expressions
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003Expressions
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930 Problem18DenseMonomialEnumeration20260930
open Problem18P34Subfield20261003Elimination Problem18PolynomialCompression20261001
open Problem18BoundedEncoding20260930 Problem18SpecializationSafeElimination20261001
open Problem18QuantifierElimination20261001 Problem18ExpressionCoefficientBackend20261001
open Problem18FixedComponentTest20261001 Problem18ComponentParameters20261001
variable {K L R σ : Type*} [Field K] [Field L] [CommRing R] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

@[simp] theorem interpretCounted_map (g : R →+* K) (x : σ → K) (p : PolyExpr σ R) :
    interpretCounted (f.comp g) (fun i=>f (x i)) p=
      (f (interpretCounted g x p).1,(interpretCounted g x p).2) := by
  induction p <;> simp_all [interpretCounted]

@[simp] theorem evaluateVector_map {m : Nat} (g : R →+* K) (x : σ → K) (v : Vector (PolyExpr σ R) m) :
    evaluateVector (f.comp g) (fun i=>f (x i)) v=
      ((evaluateVector g x v).1.map f,(evaluateVector g x v).2) := by
  apply Prod.ext
  · ext i hi
    simp [evaluateVector]
  · simp only [evaluateVector_cost]

@[simp] theorem template_map {n : Nat} (g : R →+* K) (x : σ → K) (p : PolyExpr (σ⊕Fin n) R) (d : Nat) :
    evaluateTemplate (f.comp g) (fun i=>f (x i)) p d=
      ((evaluateTemplate g x p d).1.map f,(evaluateTemplate g x p d).2) := by
  exact evaluateVector_map f g x _

@[simp] theorem int_comp : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext; simp

@[simp] theorem int_template_map {n : Nat} (x : σ → K) (p : PolyExpr (σ⊕Fin n) ℤ) (d : Nat) :
    evaluateTemplate (Int.castRingHom L) (fun i=>f (x i)) p d=
      ((evaluateTemplate (Int.castRingHom K) x p d).1.map f,(evaluateTemplate (Int.castRingHom K) x p d).2) := by
  simpa only [int_comp] using template_map f (Int.castRingHom K) x p d

section Finite
variable [Fintype K] [Fintype L]
@[simp] theorem clauseRows_map {c0 m : Nat} (c : Problem18QuantifierElimination20261001.Clause (Fin (c0+m)) ℤ)
    (a : Fin c0 → K) :
    clauseRows c (fun i=>f (a i))=
      (clauseRows c a).map (fun z=>(z.1.map f,z.2)) := by
  simp [clauseRows,List.map_map,Function.comp_def]

@[simp] theorem rowData_map (n d : Nat) (rows : List (DenseInput n d K)) :
    rowData n d (rows.map (fun v=>v.map f))=fun r j=>f (rowData n d rows r j) := by
  funext r j
  simp only [rowData,compress_map]
  have hd : (Vector.ofFn (fun _ : Fin (boxSize n d)=>(0:L)))=
      (Vector.ofFn (fun _ : Fin (boxSize n d)=>(0:K))).map f := by ext i hi; simp
  rw [hd,List.getD_map]
  simp
end Finite
end Mathproof.Problem18P34Subfield20261003Expressions
end

-- Module 1316/1686: Mathproof.Meta.Problem18P34Subfield20261003DecisionMap
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003DecisionMap
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18EffectiveEliminationBackend20261001
open Problem18P34Subfield20261003Elimination Problem18P34Subfield20261003Macaulay
open Problem18P34Subfield20261003Certificates Problem18P34Subfield20261003Residue
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

@[simp] theorem rowEntryLoop_map {n D : Nat} (B : Nat) (i : Fin n) (r : Vector K D)
    (a : Fin (boundedExponents n B).length) (e : Nat) :
    rowEntryLoop B i (r.map f) a e=(f (rowEntryLoop B i r a e).1,(rowEntryLoop B i r a e).2) := by
  induction e with
  | zero=>simp [rowEntryLoop]
  | succ e ih=>simp only [rowEntryLoop,ih,vget_map,powerRow_map f,read_map,map_add,map_mul]

@[simp] theorem frobeniusRowCounted_map {n D : Nat} (B : Nat) (i : Fin n) (r : Vector K D) :
    frobeniusRowCounted B D i (r.map f)=
      ((frobeniusRowCounted B D i r).1.map f,(frobeniusRowCounted B D i r).2) := by
  simpa only [frobeniusRowCounted,rowEntryLoop_map,powerRow_map f,read_map,map_sub] using countedOfFn_map f (boundedExponents n B).length (fun a => ((rowEntryLoop B i r a D).1 - Problem18ArrayElimination20260929.read (Problem18FiniteLocusRecognition20260930.powerRow B i 1) a,(rowEntryLoop B i r a D).2+1))

@[simp] theorem eliminant_low_map {n d : Nat} (vs : List (DenseInput n d K)) (i : Fin n) :
    lowCoefficients (eliminantDegree n d)
      (macaulayRows d (eliminantShift n d) (vs.map (fun v=>v.map f))).length
      (eliminantCertificate d (vs.map (fun v=>v.map f)) i).coefficients=
    ((lowCoefficients (eliminantDegree n d) (macaulayRows d (eliminantShift n d) vs).length
      (eliminantCertificate d vs i).coefficients).1.map f,
      (lowCoefficients (eliminantDegree n d) (macaulayRows d (eliminantShift n d) vs).length
      (eliminantCertificate d vs i).coefficients).2) := by
  apply Prod.ext
  · simp only [lowCoefficients,countedOfFn_fst,map_ofFn]
    ext j hj
    simp only [Vector.getElem_ofFn,macaulayRows_map,List.length_map,eliminant_vget_map,map_neg]
  · simp only [lowCoefficients_cost]

@[simp] theorem coordinateStep_map {n d : Nat} (Q : Nat) (vs : List (DenseInput n d K)) (i : Fin n) :
    coordinateStep Q d (vs.map (fun v=>v.map f)) i=
      ((coordinateStep Q d vs i).1,(coordinateStep Q d vs i).2.1.map f,(coordinateStep Q d vs i).2.2) := by
  simp only [coordinateStep,eliminant_low_map,frobeniusResidue_map,frobeniusRowCounted_map,
    eliminant_member_map,eliminant_cost_map]

@[simp] theorem coordinateSteps_map {n d : Nat} (Q : Nat) (vs : List (DenseInput n d K)) :
    coordinateSteps Q d (vs.map (fun v=>v.map f))=
      (coordinateSteps Q d vs).map (fun s=>(s.1,s.2.1.map f,s.2.2)) := by
  unfold coordinateSteps
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact coordinateStep_map f Q vs i

@[simp] theorem frobeniusSystem_map {n d : Nat} (Q : Nat) (vs : List (DenseInput n d K)) :
    frobeniusSystem Q d (vs.map (fun v=>v.map f))=(frobeniusSystem Q d vs).map (fun v=>v.map f) := by
  simp only [frobeniusSystem,coordinateSteps_map,List.map_append,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro v hv
  exact targetRow_map f _ v

@[simp] theorem finiteRationalDecide_map {n d : Nat} (Q : Nat) (vs : List (DenseInput n d K)) :
    finiteRationalDecide Q d (vs.map (fun v=>v.map f))=finiteRationalDecide Q d vs := by
  have ht : (vs.map (fun v=>v.map f)).map (targetRow d (frobeniusDegree n d))=
      (vs.map (targetRow d (frobeniusDegree n d))).map (fun v=>v.map f) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact targetRow_map f _ v
  simp only [finiteRationalDecide,coordinateSteps_map,List.map_map,List.all_map,Function.comp_def,ht]
  have hg := geometricFeasible_map f (vs.map (targetRow d (frobeniusDegree n d)) ++ (coordinateSteps Q d vs).map (fun s=>s.2.1))
  simp only [List.map_append,List.map_map,Function.comp_def] at hg
  rw [hg]
end Mathproof.Problem18P34Subfield20261003DecisionMap
end

-- Module 1317/1686: Mathproof.Meta.Problem18P34Subfield20261003Extraction
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003Extraction
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18PointExtraction20261001 Problem18EffectiveEliminationBackend20261001
open Problem18P34Subfield20261003Elimination Problem18P34Subfield20261003Macaulay
open Problem18P34Subfield20261003Certificates Problem18P34Subfield20261003DecisionMap
open Problem18BoundedMacaulay20260930
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

@[simp] theorem unitTarget_map (n : Nat) : unitTarget (K:=L) n=(unitTarget (K:=K) n).map f := by
  ext i hi
  simp [unitTarget,constantRow,apply_ite]

@[simp] theorem coordRows_map {n B : Nat} (vs : List (DenseInput n B K)) :
    coordRows B (vs.map (fun v=>v.map f))=(coordRows B vs).map (fun v=>v.map f) := by
  unfold coordRows
  rw [macaulayRows_map,unitTarget_map f,targetRow_map]
  simp only [List.map_append,List.map_cons,List.map_nil]

@[simp] theorem coordCertificate_cost_map {n B : Nat} (vs : List (DenseInput n B K)) (t : Fin n) :
    (coordCertificate B (vs.map (fun v=>v.map f)) t).fieldOps=(coordCertificate B vs t).fieldOps := by
  unfold coordCertificate
  rw [coordRows_map,powerRow_map f]
  exact certificate_cost_map f _ _

@[simp] theorem coordValue_map {n B : Nat} (vs : List (DenseInput n B K)) (t : Fin n) :
    coordValue B (vs.map (fun v=>v.map f)) t=f (coordValue B vs t) := by
  unfold coordValue coordCertificate
  rw [coordRows_map,powerRow_map f]
  simp only [certificate_vget_map,macaulayRows_map,List.length_map]

@[simp] theorem extractPoint_map {n d : Nat} (Q : Nat) (vs : List (DenseInput n d K)) :
    extractPoint Q d (vs.map (fun v=>v.map f))=
      ((fun t=>f ((extractPoint Q d vs).1 t)),(extractPoint Q d vs).2) := by
  have hc (t : Fin n) : (coordCertificate (frobeniusDegree n d) (frobeniusSystem Q d (vs.map (fun v=>v.map f))) t).fieldOps=(coordCertificate (frobeniusDegree n d) (frobeniusSystem Q d vs) t).fieldOps := by
    exact (congrArg (fun rs : List (DenseInput n (frobeniusDegree n d) L) => (coordCertificate (frobeniusDegree n d) rs t).fieldOps) (frobeniusSystem_map f Q vs)).trans (coordCertificate_cost_map f _ t)
  simp only [extractPoint,hc,frobeniusSystem_map,coordinateSteps_map,coordValue_map,
    coordCertificate_cost_map,List.map_map,Function.comp_def]
end Mathproof.Problem18P34Subfield20261003Extraction
end

-- Module 1318/1686: Mathproof.Meta.Problem18P34Subfield20261003Semantics
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003Semantics
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18PointExtraction20261001 Problem18PolynomialCompression20261001
open Problem18ComponentParameters20261001 Problem18ComponentParametersGeom20261001 Problem18CollisionLocus20261001
open Problem18QuantifierElimination20261001 Problem18QuantifiedFormulaElimination20261001
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18P34Subfield20261003Elimination Problem18P34Subfield20261003Expressions
open Problem18P34Subfield20261003DecisionMap Problem18P34Subfield20261003Extraction

/-- Rational-point Frobenius exponent, separate from the arithmetic field size. -/
class SolverSize (K : Type*) where
  value : Nat

def SolverSize.card (K : Type*) [SolverSize K] : Nat := SolverSize.value (K:=K)

instance (priority := 10) standardSolverSize (K : Type*) [Fintype K] : SolverSize K := ⟨Fintype.card K⟩

variable {K L : Type*} [Field K] [DecidableEq K] [Fintype K] [SolverSize K]
variable [Field L] [DecidableEq L] [Fintype L] [SolverSize L]

def clauseRun {c0 m : Nat} (c : Clause (Fin (c0+m)) Int) (a : Fin c0→K) : Bool×Nat :=
  let evs:=clauseRows c a
  let r:=finiteRationalDecide (SolverSize.card K) (clauseDeg c) (evs.map Prod.fst)
  (r.1,(evs.map Prod.snd).sum+r.2)

def patternRun (n d : Nat) (pat : Σ k:Nat,Fin k→Fin (boxSize n (cpE n d)))
    (a : Fin (boxSize n d*boxSize n d)→K) : Bool×Nat :=
  let rs := (clauses (qe (template n d pat))).map fun c=>clauseRun c a
  (rs.any (·.1),(rs.map (·.2)).sum)

def fixedTest (n d : Nat) (rows : List (DenseInput n d K)) : Bool×Nat :=
  let comp:=compress rows
  let a:=flatData (rowData n d rows)
  let rs := (patterns (boxSize n (cpE n d))).map fun pat=>patternRun n d pat a
  (rs.any (·.1),comp.2+(rs.map (·.2)).sum)

def candRun (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) : Bool×Nat :=
  clauseRun pc.2 a

def childFrom (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) :
    List (DenseInput n (collDeg n d) K)×Nat :=
  let e:=extractPoint (SolverSize.card K) (clauseDeg pc.2) ((clauseRows pc.2 a).map Prod.fst)
  (childRowsOf pc.1.1 (Fin.init e.1),e.2)

def child (n d : Nat) (rows : List (DenseInput n d K)) : List (DenseInput n (collDeg n d) K)×Nat :=
  let a:=flatData (rowData n d rows)
  let cost:=(compress rows).2+((childCands n d).map fun pc=>(candRun n d a pc).2).sum
  match (childCands n d).find? (fun pc=>(candRun n d a pc).1) with
  | some pc=>((childFrom n d a pc).1,cost+(childFrom n d a pc).2)
  | none=>([],cost)

variable (f : K→+*L) (hQ : SolverSize.card L=SolverSize.card K)
include hQ
@[simp] theorem clauseRun_map {c0 m : Nat} (c : Clause (Fin (c0+m)) Int) (a : Fin c0→K) :
    clauseRun c (fun i=>f (a i))=clauseRun c a := by
  have hv : ((clauseRows c a).map (fun z=>(z.1.map f,z.2))).map Prod.fst=
      ((clauseRows c a).map Prod.fst).map (fun v=>v.map f) := by simp [List.map_map,Function.comp_def]
  have hd := finiteRationalDecide_map f (SolverSize.card K) ((clauseRows c a).map Prod.fst)
  simp only [List.map_map,Function.comp_def] at hd
  simp only [clauseRun,clauseRows_map,hv,hQ,List.map_map,Function.comp_def,hd]

@[simp] theorem patternRun_map (n d : Nat) (pat : Σ k:Nat,Fin k→Fin (boxSize n (cpE n d)))
    (a : Fin (boxSize n d*boxSize n d)→K) :
    patternRun n d pat (fun i=>f (a i))=patternRun n d pat a := by
  simp_rw [patternRun,clauseRun_map f hQ]

@[simp] theorem fixedTest_map (n d : Nat) (rows : List (DenseInput n d K)) :
    fixedTest n d (rows.map (fun v=>v.map f))=fixedTest n d rows := by
  have hp (pat) : patternRun n d pat (flatData (fun r j=>f (rowData n d rows r j)))=patternRun n d pat (flatData (rowData n d rows)) := patternRun_map f hQ n d pat _
  simp only [fixedTest,compress_map,rowData_map,hp]

omit hQ in
@[simp] theorem childRowsOf_map {n d : Nat} (k : Nat) (u : Fin (k*childBox n d)→K) :
    childRowsOf k (fun i=>f (u i))=(childRowsOf k u).map (fun v=>v.map f) := by
  simp only [childRowsOf,List.map_ofFn]
  congr 1
  funext i
  ext j hj
  simp [unflat]

@[simp] theorem childFrom_map (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) :
    childFrom n d (fun i=>f (a i)) pc=
      ((childFrom n d a pc).1.map (fun v=>v.map f),(childFrom n d a pc).2) := by
  have hv : ((clauseRows pc.2 a).map (fun z=>(z.1.map f,z.2))).map Prod.fst=
      ((clauseRows pc.2 a).map Prod.fst).map (fun v=>v.map f) := by simp [List.map_map,Function.comp_def]
  simp only [childFrom,clauseRows_map,hv,hQ,extractPoint_map]
  apply Prod.ext
  · exact childRowsOf_map f _ _
  · rfl

@[simp] theorem child_map (n d : Nat) (rows : List (DenseInput n d K)) :
    child n d (rows.map (fun v=>v.map f))=
      ((child n d rows).1.map (fun v=>v.map f),(child n d rows).2) := by
  have hc (pc : Cand n d) : clauseRun pc.2 (flatData (fun r j=>f (rowData n d rows r j)))=clauseRun pc.2 (flatData (rowData n d rows)) := clauseRun_map f hQ pc.2 _
  have hf (pc : Cand n d) : childFrom n d (flatData (fun r j=>f (rowData n d rows r j))) pc=((childFrom n d (flatData (rowData n d rows)) pc).1.map (fun v=>v.map f),(childFrom n d (flatData (rowData n d rows)) pc).2) := childFrom_map f hQ n d _ pc
  simp only [child,compress_map,rowData_map,candRun,hc,hf]
  split <;> rfl

omit hQ
theorem clauseRun_standard (h : SolverSize.card K=Fintype.card K)
    {c0 m : Nat} (c : Clause (Fin (c0+m)) Int) (a : Fin c0→K) :
    clauseRun c a=Problem18FixedComponentTest20261001.clauseRun c a := by simp only [clauseRun,h,Problem18FixedComponentTest20261001.clauseRun]

theorem fixedTest_standard (h : SolverSize.card K=Fintype.card K)
    (n d : Nat) (rows : List (DenseInput n d K)) :
    fixedTest n d rows=Problem18FixedComponentTest20261001.fixedTest n d rows := by
  simp_rw [fixedTest,patternRun,clauseRun_standard h]
  rfl

theorem child_standard (h : SolverSize.card K=Fintype.card K)
    (n d : Nat) (rows : List (DenseInput n d K)) :
    child n d rows=Problem18CollisionChild20261001.child n d rows := by
  simp_rw [child,candRun,clauseRun_standard h,childFrom,h]
  rfl
end Mathproof.Problem18P34Subfield20261003Semantics
end

-- Module 1320/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFiniteParameterSolver
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteFiniteParameterSolver
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteSolverDecisionCost20261002 Problem18IMPConcreteEliminationBounds20261001
noncomputable section

def geoNames : GNames := ⟨"P34.geo.t","P34.geo.R","P34.geo.in","P34.geo.out","P34.answer","P34.geo.k"⟩
theorem geoNames_valid : geoNames.Valid canonical names.q := by
  constructor
  · decide
  · simp [geoNames,GNames.list,regNames,scalarNames,canonical,extraNames] <;> decide

def reserve (n d count : Nat) : Nat :=
  rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
    ((count+n)*lenM n (geoE n (frobeniusDegree n d)))

def wordConstant (n d count : Nat) : Nat :=
  slots n d count (reserve n d count)+count+n+lenM n (eliminantShift n d)+lenD n d+
    lenM n (geoE n (frobeniusDegree n d))+rowLength n d+1

def program (n d count : Nat) : Com :=
  .seq (Problem18ConcreteSolverSetup20261002.program n d count (reserve n d count))
    (Problem18ConcreteSolverDecision20261002.program names geoNames n d count (reserve n d count))

def coefficient (n d count : Nat) : Nat := decisionCoeff n d count+19

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] (F : FieldPresentation K)

/-- A physical dense input layout and word bounds, with no solver, oracle,
certificate, mathematical decision, or execution supplied as a hypothesis. -/
structure Input (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS (slots n d vs.length (reserve n d vs.length)) B σ
  zero : val F canonical names.q.WS σ 0=0
  rows : ∀ u (hu : u<vs.length) k (hk : k<lenD n d),
    val F canonical names.q.WS σ
      (original n d vs.length (reserve n d vs.length)+u*lenD n d+k)=read vs[u] ⟨k,hk⟩
  cardinal : σ.vars names.qr=SolverSize.card K
  cardinal_word : SolverSize.card K<B
  format_word : wordConstant n d vs.length<B
  tape : σ.InpBounded B

/-- One fixed native program for each format, with complete automatic setup,
correctness, and an explicit bound on its native instruction cost. -/
theorem run (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Input F n d B vs σ) :
    ∃ τ, Run B (program n d vs.length) σ τ
        (macroBudget F*coefficient n d vs.length*((SolverSize.card K).size+1)) ∧
      (τ.vars geoNames.z=1 ↔ (finiteRationalDecide (SolverSize.card K) d vs).1=true) ∧
      τ.vars geoNames.z≤1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hb:=h.format_word
  unfold wordConstant at hb
  obtain ⟨σ1,hr1,hL1,hframe1,hi1,ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F n d (reserve n d vs.length) (SolverSize.card K) B vs σ
      h.slots h.zero h.rows h.cardinal h.cardinal_word (by omega) (by omega) (by omega) h.tape
  obtain ⟨τ,hr2,hans,hansB,hi2,ho2⟩ :=
    Problem18ConcreteSolverDecision20261002.decision_run F names names_valid geoNames geoNames_valid
      n d (reserve n d vs.length) (SolverSize.card K) B vs σ1 hL1 le_rfl (by omega) (by omega) (by omega)
  refine ⟨τ,(hr1.seq hr2).mono ?_,hans,hansB,hi2.trans hi1,ho2.trans ho1⟩
  have hc:=decision_cost F names geoNames n d vs.length (reserve n d vs.length) (SolverSize.card K)
  have h1 : 1 ≤ macroBudget F := (concrete_costBound F).one
  unfold coefficient
  nlinarith

/-- Exact rational-point decision on every finite geometric locus, including
singular/nonreduced systems and the empty locus, using the actual native program. -/
theorem run_correct (hcard : SolverSize.card K=Fintype.card K) (n d B : Nat) (vs : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hfin : (MvPolynomial.zeroLocus (AlgebraicClosure K)
      (Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
        (fs.toFinset : Set (MvPolynomial (Fin n) K)))).Finite)
    (σ : Env) (h : Input F n d B vs σ) :
    ∃ τ, Run B (program n d vs.length) σ τ
        (macroBudget F*coefficient n d vs.length*((SolverSize.card K).size+1)) ∧
      (τ.vars geoNames.z=1 ↔ ∃ y : Fin n→K,∀ f∈fs,MvPolynomial.eval y f=0) ∧
      τ.vars geoNames.z≤1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,ha,hb,hi,ho⟩:=run F n d B vs σ h
  exact ⟨τ,hr,ha.trans (finiteRationalDecide_correct (SolverSize.card K) d hcard vs fs hv hfin),hb,hi,ho⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteFiniteParameterSolver
end

-- Module 1322/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClauseDecision
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteFiniteParameterSolver (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
noncomputable section
def anchor_m1321 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def reserve {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  max (Problem18P34Subfield20261003NConcreteFiniteParameterSolver.reserve (m+1) (clauseDeg cl) (sysExprs cl).length)
    (5+c0+D)

def inputBase {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  original (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D)

def size {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  slots (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D)

def program {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Com :=
  .seq (clauseLoadCom (fieldMacros anchor_m1321) names.q names.fn.ci (.lit 5) (.lit (5+c0))
    (.lit (inputBase cl D)) (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0)
    (.seq (Problem18ConcreteSolverSetup20261002.program (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D))
      (Problem18ConcreteSolverDecision20261002.program names geoNames (m+1) (clauseDeg cl)
        (sysExprs cl).length (reserve cl D)))

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] (F : FieldPresentation K)

def cost {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  clauseLoadCost (fieldMacros F) (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
    (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0+
  (19+Problem18ConcreteSolverDecision20261002.cost F names geoNames (m+1) (clauseDeg cl)
    (sysExprs cl).length (reserve cl D) (SolverSize.card K))

/-- Evaluate the actual coefficient expressions and then run the concrete
finite-parameter solver. The input is the coefficient data, not pre-evaluated equations. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D B : Nat) (a : Fin c0→K) (σ : Env)
    (hS : Slots F canonical names.q.WS (size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hQ : σ.vars names.qr=SolverSize.card K) (hQB : SolverSize.card K<B)
    (hb : ∀ p∈sysExprs cl,∀ e∈rowExprs p (clauseDeg cl),polyDepth e ≤ D ∧ constBound e<B)
    (ha : ∀i:Fin c0,val F canonical names.q.WS σ (5+i.val)=a i)
    (hwords : (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
      lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (frobeniusDegree (m+1) (clauseDeg cl)))+
      rowLength (m+1) (clauseDeg cl)<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program cl D) σ τ (cost F cl D) ∧
      (τ.vars geoNames.z=1 ↔ (Problem18P34Subfield20261003Semantics.clauseRun cl a).1=true) ∧ τ.vars geoNames.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have hres : 5+c0+D ≤ reserve cl D:=le_max_right _ _
  have hrs : reserve cl D ≤ source (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D):=le_max_left _ _
  have hprefix : 5+c0+D ≤ inputBase cl D := by
    unfold inputBase original system temp2 temp1 residueBase coefficients query
    omega
  have hfit : inputBase cl D+(sysExprs cl).length*lenD (m+1) (clauseDeg cl)<size cl D := by
    unfold size slots inputBase; omega
  have hciS : names.fn.ci ∉ regNames canonical := by decide
  have hciW : names.fn.ci ≠ names.q.WS := by decide
  obtain ⟨σ0,hr0,hS0,hrows0,hframe0,hreg0,harr0,hi0,ho0⟩ :=
    clauseRows_run (fieldMacros F) names.q names.fn.ci hciS hciW (.lit 5) (.lit (5+c0))
      (.lit (inputBase cl D)) [] (by simp) trivial trivial trivial cl a (D:=D)
      le_rfl hprefix hS (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega))
      (by exact Nat.le_of_lt hfit) hb ha
  let vs := (clauseRows cl a).map Prod.fst
  have hvs : vs.length=(sysExprs cl).length := by simp [vs,clauseRows]
  have hz0 : val F canonical names.q.WS σ0 0=0 :=
    (hframe0 0 (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hz
  have hQ0 : σ0.vars names.qr=SolverSize.card K :=
    (hreg0 names.qr names_valid.qr.1 (by decide)).trans hQ
  obtain ⟨σ1,hr1,hL1,hv1,hi1,ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F (m+1) (clauseDeg cl) (reserve cl D) (SolverSize.card K) B vs σ0
      (by simpa only [hvs,size] using hS0) hz0
      (by intro u hu k hk; simpa only [vs,List.getElem_map,hvs,inputBase,lenD] using hrows0 u
            (by simpa only [vs,List.length_map] using hu) ⟨k,hk⟩)
      hQ0 hQB (by rw [hvs]; omega) (by omega) (by omega)
      (by simpa only [Env.InpBounded,hi0] using htape)
  have hreserve : Problem18P34Subfield20261003NConcreteFiniteParameterSolver.reserve (m+1) (clauseDeg cl) vs.length ≤ reserve cl D := by
    rw [hvs]; exact le_max_left _ _
  obtain ⟨τ,hr2,hans,hansB,hi2,ho2⟩ :=
    Problem18ConcreteSolverDecision20261002.decision_run F names names_valid geoNames geoNames_valid
      (m+1) (clauseDeg cl) (reserve cl D) (SolverSize.card K) B vs σ1 hL1 hreserve
      (by rw [hvs]; omega) (by omega) (by omega)
  refine ⟨τ,?_,hans,hansB,hi2.trans (hi1.trans hi0),ho2.trans (ho1.trans ho0)⟩
  simpa only [program,cost,clauseLoadCom_uniform anchor_m1321 F,hvs,lenD] using hr0.seq (hr1.seq hr2)

end
end Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
end

-- Module 1324/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClausePolynomial
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteClausePolynomial
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteFiniteParameterSolver (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001 Problem18P34Subfield20261003NConcreteClauseDecision
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ConcreteClauseCost20261002 Problem18ConcreteSolverDecisionCost20261002
noncomputable section

def coefficient {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  clauseCoefficient (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
    (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0+
  19+decisionCoeff (m+1) (clauseDeg cl) (sysExprs cl).length

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] (F : FieldPresentation K)

theorem cost_bound {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) :
    cost F cl D ≤ macroBudget F*coefficient cl D*((SolverSize.card K).size+1) := by
  have hl:=clause_cost F (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
    (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0
  have hd:=decision_cost F names geoNames (m+1) (clauseDeg cl) (sysExprs cl).length
    (Problem18P34Subfield20261003NConcreteClauseDecision.reserve cl D) (SolverSize.card K)
  have h1: 1 ≤ macroBudget F := (concrete_costBound F).one
  have hs:=Nat.le_mul_of_pos_right
    (macroBudget F*clauseCoefficient (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
      (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0)
    (show 0<(SolverSize.card K).size+1 by omega)
  unfold cost coefficient
  nlinarith

theorem run_bounded {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D B : Nat) (a : Fin c0→K) (σ : Env)
    (hS : Slots F canonical names.q.WS (size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hQ : σ.vars names.qr=SolverSize.card K) (hQB : SolverSize.card K<B)
    (hb : ∀ p∈sysExprs cl,∀ e∈rowExprs p (clauseDeg cl),polyDepth e ≤ D ∧ constBound e<B)
    (ha : ∀i:Fin c0,val F canonical names.q.WS σ (5+i.val)=a i)
    (hwords : (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
      lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (frobeniusDegree (m+1) (clauseDeg cl)))+
      rowLength (m+1) (clauseDeg cl)<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program cl D) σ τ (macroBudget F*coefficient cl D*((SolverSize.card K).size+1)) ∧
      (τ.vars geoNames.z=1 ↔ (Problem18P34Subfield20261003Semantics.clauseRun cl a).1=true) ∧ τ.vars geoNames.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,ha,hz,hi,ho⟩:=Problem18P34Subfield20261003NConcreteClauseDecision.run F cl D B a σ hS hz hQ hQB hb ha hwords htape
  exact ⟨τ,hr.mono (cost_bound F cl D),ha,hz,hi,ho⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteClausePolynomial
end

-- Module 1325/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteSolverArrayScope
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteSolverArrayScope
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPElim20261001
open Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPConst20261001
open Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPCertRows20261001
open Problem18ClaudeIMPCert20261001
open Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPMulX20261001
open Problem18ClaudeIMPResidue20261001
open Problem18ClaudeIMPFrobenius20261001
open Problem18ClaudeIMPFrobRow20261001
open Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeIMPGeometric20261001
open Problem18ClaudeIMPGather20261001
open Problem18ClaudeIMPConsts20261001
open Problem18ClaudePolyExprCom20261001
noncomputable section

def Scoped (r : FieldNames) (c : Com) : Prop := arrayWrites c ⊆ {r.mem,r.scratch}
@[simp] theorem scope_skip (r : FieldNames) : Scoped r .skip := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_assign (r : FieldNames) (x : String) (e : Expr) : Scoped r (.assign x e) := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_store (r : FieldNames) (a b : Expr) : Scoped r (.store r.mem a b) := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_seq (r : FieldNames) (c d : Com) : Scoped r (.seq c d) ↔ Scoped r c ∧ Scoped r d := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_ite (r : FieldNames) (b : Cond) (c d : Com) : Scoped r (.ite b c d) ↔ Scoped r c ∧ Scoped r d := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_while (r : FieldNames) (b : Cond) (c : Com) : Scoped r (.while b c) ↔ Scoped r c := Iff.rfl
@[simp] theorem scope_call (r : FieldNames) (a b o : Expr) (c : Com) : Scoped r (call r a b o c) ↔ Scoped r c := by simp [call]
@[simp] theorem scope_mcall (r : FieldNames) (q : RNames) (c : Com) (a b o : Expr) : Scoped r (mcall r q c a b o) ↔ Scoped r c := by simp [mcall]

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}
structure ScopedMacros (M : FieldMacros F r) : Prop where
  copy : Scoped r M.copy
  add : Scoped r M.add
  neg : Scoped r M.neg
  sub : Scoped r M.sub
  mul : Scoped r M.mul
  inv : Scoped r M.inv
  pow : Scoped r M.pow
  eq : Scoped r M.eq

theorem field_scoped (F : FieldPresentation K) : ScopedMacros (fieldMacros F) := by
  constructor <;> dsimp only [fieldMacros] <;> unfold Scoped <;> decide

@[simp] theorem scope_gather (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (S O : Expr) (tbl : List (Option Nat)) (j : Nat) : Scoped r (gatherCom M q S O tbl j) := by
  induction tbl generalizing j with
  | nil => simp [gatherCom]
  | cons a as ih => simp [gatherCom,hM.copy,ih]

@[simp] theorem scope_IMPAxpy_axpyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPAxpy20261001.axpyBody M q D S) := by
  simp [Problem18ClaudeIMPAxpy20261001.axpyBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPAxpy_axpyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPAxpy20261001.axpyLoop M q D S) := by
  simp [Problem18ClaudeIMPAxpy20261001.axpyLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCopy_copyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCopy20261001.copyBody M q D S) := by
  simp [Problem18ClaudeIMPCopy20261001.copyBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCopy_copyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCopy20261001.copyLoop M q D S) := by
  simp [Problem18ClaudeIMPCopy20261001.copyLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPPivot_pivotBody (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPPivot20261001.pivotBody M q) := by
  simp [Problem18ClaudeIMPPivot20261001.pivotBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPPivot_pivotLoop (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPPivot20261001.pivotLoop M q) := by
  simp [Problem18ClaudeIMPPivot20261001.pivotLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPElim_rowElimBody (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPElim20261001.rowElimBody M q) := by
  simp [Problem18ClaudeIMPElim20261001.rowElimBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPElim_elimPhase (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPElim20261001.elimPhase M q) := by
  simp [Problem18ClaudeIMPElim20261001.elimPhase,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPReduce_stepBody (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPReduce20261001.stepBody M q) := by
  simp [Problem18ClaudeIMPReduce20261001.stepBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPReduce_reduceLoop (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPReduce20261001.reduceLoop M q) := by
  simp [Problem18ClaudeIMPReduce20261001.reduceLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPZero_zeroBody (M : FieldMacros F r) (q : RNames) (z k : String) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPZero20261001.zeroBody M q z k) := by
  simp [Problem18ClaudeIMPZero20261001.zeroBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPZero_zeroTest (M : FieldMacros F r) (q : RNames) (z k : String) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPZero20261001.zeroTest M q z k) := by
  simp [Problem18ClaudeIMPZero20261001.zeroTest,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPConst_constBody (r : FieldNames) (q : RNames) (ci : String) (S : Expr) :
    Scoped r (Problem18ClaudeIMPConst20261001.constBody r q ci S) := by
  simp [Problem18ClaudeIMPConst20261001.constBody]

@[simp] theorem scope_IMPConst_constLoad (r : FieldNames) (q : RNames) (ci : String) (S : Expr) (v : ℕ) :
    Scoped r (Problem18ClaudeIMPConst20261001.constLoad r q ci S v) := by
  simp [Problem18ClaudeIMPConst20261001.constLoad]

@[simp] theorem scope_constE (r : FieldNames) (q : RNames) (ci : String) (S V : Expr) :
    Scoped r (constLoadE r q ci S V) := by simp [constLoadE]
@[simp] theorem scope_consts (r : FieldNames) (q : RNames) (ci : String) (S : Expr)
    (vs : List Nat) (j : Nat) : Scoped r (constsCom r q ci S vs j) := by
  induction vs generalizing j with
  | nil => simp [constsCom]
  | cons a as ih => simp [constsCom,ih]

@[simp] theorem scope_IMPCertBuild_fillBody (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.fillBody r q an base) := by
  simp [Problem18ClaudeIMPCertBuild20261001.fillBody]

@[simp] theorem scope_IMPCertBuild_fillLoop (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.fillLoop r q an base) := by
  simp [Problem18ClaudeIMPCertBuild20261001.fillLoop]

@[simp] theorem scope_IMPCertBuild_mapBody (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) (hc : Scoped r c) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.mapBody r q c D S) := by
  simp [Problem18ClaudeIMPCertBuild20261001.mapBody,hc]

@[simp] theorem scope_IMPCertBuild_mapLoop (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) (hc : Scoped r c) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.mapLoop r q c D S) := by
  simp [Problem18ClaudeIMPCertBuild20261001.mapLoop,hc]

@[simp] theorem scope_IMPCertRows_buildBody (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCertRows20261001.buildBody M q an) := by
  simp [Problem18ClaudeIMPCertRows20261001.buildBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCertRows_buildLoop (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCertRows20261001.buildLoop M q an) := by
  simp [Problem18ClaudeIMPCertRows20261001.buildLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCert_certCom (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCert20261001.certCom M q an) := by
  simp [Problem18ClaudeIMPCert20261001.certCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_macGathers (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (mn : MNames) (n d E : Nat) (as : List (FinExponent n)) (j : Nat) :
    Scoped r (macGathers M q mn n d E as j) := by
  induction as generalizing j with
  | nil => simp [macGathers]
  | cons a as ih => simp [macGathers,hM,ih]

@[simp] theorem scope_IMPMacaulay_macBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : Nat) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMacaulay20261001.macBody M q mn n d E) := by
  simp [Problem18ClaudeIMPMacaulay20261001.macBody,hM]

@[simp] theorem scope_IMPMacaulay_macLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMacaulay20261001.macLoop M q mn n d E) := by
  simp [Problem18ClaudeIMPMacaulay20261001.macLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPMulX_mulXBody (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMulX20261001.mulXBody M q j C W O D T) := by
  simp [Problem18ClaudeIMPMulX20261001.mulXBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPMulX_mulXCom (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMulX20261001.mulXCom M q j C W O D T) := by
  simp [Problem18ClaudeIMPMulX20261001.mulXCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPResidue_mulModBody (M : FieldMacros F r) (q : RNames) (mj xj : String) (C Qe A X1 X2 : Expr)
    (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPResidue20261001.mulModBody M q mj xj C Qe A X1 X2 D) := by
  simp [Problem18ClaudeIMPResidue20261001.mulModBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPResidue_mulModCom (M : FieldMacros F r) (q : RNames) (mj xj : String) (C P Qe A X1 X2 : Expr)
    (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPResidue20261001.mulModCom M q mj xj C P Qe A X1 X2 D) := by
  simp [Problem18ClaudeIMPResidue20261001.mulModCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_oneCom (M : FieldMacros F r) (q : RNames) (ci : String) (A : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.oneCom M q ci A D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.oneCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_sqmulCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.sqmulCom M q fn C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.sqmulCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_stepBody (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.stepBody M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.stepBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_loopCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.loopCom M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.loopCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_frobCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.frobCom M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.frobCom,Problem18ClaudeIMPHalve20261001.halveCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_subOneAt (M : FieldMacros F r) (q : RNames) (ci : String) (O T1 T2 : Expr) (p : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.subOneAt M q ci O T1 T2 p) := by
  simp [Problem18ClaudeIMPFrobRow20261001.subOneAt,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_frobRowCom (M : FieldMacros F r) (q : RNames) (ci : String) (Rr O T1 T2 : Expr)
    {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.frobRowCom M q ci Rr O T1 T2 Bdeg D i) := by
  simp [Problem18ClaudeIMPFrobRow20261001.frobRowCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]
  split_ifs <;> simp [hM]

@[simp] theorem scope_IMPFrobRow_negBody (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.negBody M q ci Src C) := by
  simp [Problem18ClaudeIMPFrobRow20261001.negBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_negLoadCom (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.negLoadCom M q ci Src C D) := by
  simp [Problem18ClaudeIMPFrobRow20261001.negLoadCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_frobRowFullCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.frobRowFullCom M q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i) := by
  simp [Problem18ClaudeIMPFrobRow20261001.frobRowFullCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPRowGather_rgBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPRowGather20261001.rgBody M q mn Ls tbl) := by
  simp [Problem18ClaudeIMPRowGather20261001.rgBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPRowGather_rgLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPRowGather20261001.rgLoop M q mn Ls tbl) := by
  simp [Problem18ClaudeIMPRowGather20261001.rgLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPGeometric_geoCom (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPGeometric20261001.geoCom M q gn n d) := by
  simp [Problem18ClaudeIMPGeometric20261001.geoCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

end
end Mathproof.Problem18P34Subfield20261003NConcreteSolverArrayScope
end

-- Module 1326/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteSolverScopeAssembly
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteSolverScopeAssembly
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18P34Subfield20261003NConcreteSolverArrayScope
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPGeometric20261001
open Problem18ClaudeIMPFrobenius20261001 Problem18ClaudePolyExprCom20261001
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteFiniteParameterSolver (geoNames)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18BoundedEncoding20260930 (PolyExpr)
noncomputable section

@[simp] theorem scope_point (q : RNames) (an : ANames) :
    Scoped canonical (Problem18ConcreteSolverPoint20261001.coordinateProgram q an) := by
  simp [Problem18ConcreteSolverPoint20261001.coordinateProgram,field_scoped]

@[simp] theorem scope_certificate (q : RNames) (mn : MNames) (an : ANames) (n d E R : Nat)
    (v : Vector Nat (R*lenL n d E)) (query : Vector Nat (lenL n d E)) :
    Scoped canonical (Problem18ConcreteSolverCertificate20261001.program q mn an n d E R v query) := by
  simp [Problem18ConcreteSolverCertificate20261001.program,field_scoped]

@[simp] theorem scope_eliminant (q : RNames) (mn : MNames) (an : ANames) (n d : Nat) (i : Fin n) :
    Scoped canonical (Problem18ConcreteSolverEliminant20261002.program q mn an n d i) := by
  simp [Problem18ConcreteSolverEliminant20261002.program]

@[simp] theorem scope_frob (q : RNames) (mn : MNames) (an : ANames) (fn : FNames) (qr : String)
    (a : Problem18ConcreteSolverFrobenius20261002.Region) (n d count ov : Nat) (i : Fin n) :
    Scoped canonical (Problem18ConcreteSolverFrobenius20261002.program q mn an fn qr a n d count ov i) := by
  simp [Problem18ConcreteSolverFrobenius20261002.program,
    Problem18ConcreteSolverFrobenius20261002.frobProgram,field_scoped]

@[simp] theorem scope_step (a : Names) (n d count reserve : Nat) (i : Fin n) :
    Scoped canonical (step a n d count reserve i) := by
  simp [step,Problem18ConcreteSolverControl20261002.accumulate]

@[simp] theorem scope_loop (a : Names) (n d count reserve k : Nat) :
    Scoped canonical (Problem18ConcreteSolverCoordinateLoop20261002.program a n d count reserve k) := by
  induction k with
  | zero => simp [Problem18ConcreteSolverCoordinateLoop20261002.program]
  | succ k ih =>
    simp only [Problem18ConcreteSolverCoordinateLoop20261002.program]
    split_ifs <;> simp [ih]

@[simp] theorem scope_system (a : Names) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverSystem20261002.copyProgram a n d count reserve) := by
  simp [Problem18ConcreteSolverSystem20261002.copyProgram,field_scoped]

@[simp] theorem scope_build (a : Names) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverBuild20261002.program a n d count reserve) := by
  simp [Problem18ConcreteSolverBuild20261002.program]

@[simp] theorem scope_finish (a : Names) (gn : GNames) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverDecision20261002.finish a gn n d count reserve) := by
  simp [Problem18ConcreteSolverDecision20261002.finish,field_scoped]

@[simp] theorem scope_decision (a : Names) (gn : GNames) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverDecision20261002.program a gn n d count reserve) := by
  simp [Problem18ConcreteSolverDecision20261002.program]

@[simp] theorem scope_assignments (r : FieldNames) (xs : List (String × Expr)) :
    Scoped r (Problem18IMPAssignments20261002.program xs) := by
  induction xs with
  | nil => simp [Problem18IMPAssignments20261002.program]
  | cons a xs ih => rcases a with ⟨x,e⟩; simp [Problem18IMPAssignments20261002.program,ih]

@[simp] theorem scope_setup (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverSetup20261002.program n d count reserve) := by
  simp [Problem18ConcreteSolverSetup20261002.program]

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

@[simp] theorem scope_op {c : Nat} (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (ci : String) (X T : Expr) (e : PolyExpr (Fin c) Int) (k : Nat) :
    Scoped r (opCode M q ci X T e k) := by
  induction e generalizing k with
  | var i => simp [opCode]
  | const z => simp [opCode]
  | add a b ia ib => simp [opCode,ia,ib,hM.add]
  | mul a b ia ib => simp [opCode,ia,ib,hM.mul]

@[simp] theorem scope_expr {c : Nat} (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (ci : String) (X O T : Expr) (e : PolyExpr (Fin c) Int) :
    Scoped r (polyExprCom M q ci X O T e) := by simp [polyExprCom,hM,hM.copy]

@[simp] theorem scope_vec {c : Nat} (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (ci : String) (X T O : Expr) (es : List (PolyExpr (Fin c) Int)) :
    Scoped r (polyVecCom M q ci X T O es) := by
  induction es generalizing O with
  | nil => simp [polyVecCom]
  | cons e es ih => simp [polyVecCom,hM,ih]

@[simp] theorem scope_clauseLoad {c n : Nat} (M : FieldMacros F r) (hM : ScopedMacros M)
    (q : RNames) (ci : String) (X T O : Expr) (L d : Nat)
    (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (j : Nat) :
    Scoped r (Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom M q ci X T O L d ps j) := by
  induction ps generalizing j with
  | nil => simp [Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom]
  | cons p ps ih => simp [Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom,hM,ih]

@[simp] theorem scope_clause {c m : Nat} (cl : Clause (Fin (c+m)) Int) (D : Nat) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteClauseDecision.program cl D) := by
  simp [Problem18P34Subfield20261003NConcreteClauseDecision.program,field_scoped]

/-- Actual runs of these programs preserve every separate caller array. -/
theorem caller_array_preserved {B cost : Nat} {c : Com} {σ τ : Env}
    (hc : Scoped r c) (hr : Run B c σ τ cost) (a : String)
    (hm : a ≠ r.mem) (hs : a ≠ r.scratch) : τ.arrs a=σ.arrs a := by
  apply (run_frame hr).2.1 a
  intro ha
  have := hc ha
  simpa [hm,hs] using this

theorem clause_caller_array_preserved {c m B cost D : Nat} (cl : Clause (Fin (c+m)) Int)
    {σ τ : Env} (hr : Run B (Problem18P34Subfield20261003NConcreteClauseDecision.program cl D) σ τ cost)
    (a : String) (hm : a ≠ canonical.mem) (hs : a ≠ canonical.scratch) :
    τ.arrs a=σ.arrs a :=
  caller_array_preserved (scope_clause cl D) hr a hm hs

end
end Mathproof.Problem18P34Subfield20261003NConcreteSolverScopeAssembly
end

-- Module 1327/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClauseFrame
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteClauseFrame
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteFiniteParameterSolver (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18P34Subfield20261003NConcreteClauseDecision
noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] (F : FieldPresentation K)

theorem run_preserving {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D B : Nat) (a : Fin c0→K) (σ : Env)
    (hS : Slots F canonical names.q.WS (size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hQ : σ.vars names.qr=SolverSize.card K) (hQB : SolverSize.card K<B)
    (hb : ∀ p∈sysExprs cl,∀ e∈rowExprs p (clauseDeg cl),polyDepth e ≤ D ∧ constBound e<B)
    (ha : ∀i:Fin c0,val F canonical names.q.WS σ (5+i.val)=a i)
    (hwords : (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
      lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (frobeniusDegree (m+1) (clauseDeg cl)))+
      rowLength (m+1) (clauseDeg cl)<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program cl D) σ τ (cost F cl D) ∧
      (τ.vars geoNames.z=1 ↔ (Problem18P34Subfield20261003Semantics.clauseRun cl a).1=true) ∧ τ.vars geoNames.z ≤ 1 ∧
      Slots F canonical names.q.WS (size cl D) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀ bank,bank ≠ canonical.mem → bank ≠ canonical.scratch → τ.arrs bank=σ.arrs bank) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have hres : 5+c0+D ≤ reserve cl D:=le_max_right _ _
  have hrs : reserve cl D ≤ source (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D):=le_max_left _ _
  have hprefix : 5+c0+D ≤ inputBase cl D := by
    unfold inputBase original system temp2 temp1 residueBase coefficients query
    omega
  have hfit : inputBase cl D+(sysExprs cl).length*lenD (m+1) (clauseDeg cl)<size cl D := by
    unfold size slots inputBase; omega
  have hciS : names.fn.ci ∉ regNames canonical := by decide
  have hciW : names.fn.ci ≠ names.q.WS := by decide
  obtain ⟨σ0,hr0,hS0,hrows0,hframe0,hreg0,harr0,hi0,ho0⟩ :=
    clauseRows_run (fieldMacros F) names.q names.fn.ci hciS hciW (.lit 5) (.lit (5+c0))
      (.lit (inputBase cl D)) [] (by simp) trivial trivial trivial cl a (D:=D)
      le_rfl hprefix hS (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega))
      (by exact Nat.le_of_lt hfit) hb ha
  let vs := (clauseRows cl a).map Prod.fst
  have hvs : vs.length=(sysExprs cl).length := by simp [vs,clauseRows]
  have hz0 : val F canonical names.q.WS σ0 0=0 :=
    (hframe0 0 (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hz
  have hQ0 : σ0.vars names.qr=SolverSize.card K :=
    (hreg0 names.qr names_valid.qr.1 (by decide)).trans hQ
  obtain ⟨σ1,hr1,hL1,hv1,hi1,ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F (m+1) (clauseDeg cl) (reserve cl D) (SolverSize.card K) B vs σ0
      (by simpa only [hvs,size] using hS0) hz0
      (by intro u hu k hk; simpa only [vs,List.getElem_map,hvs,inputBase,lenD] using hrows0 u
            (by simpa only [vs,List.length_map] using hu) ⟨k,hk⟩)
      hQ0 hQB (by rw [hvs]; omega) (by omega) (by omega)
      (by simpa only [Env.InpBounded,hi0] using htape)
  have hreserve : Problem18P34Subfield20261003NConcreteFiniteParameterSolver.reserve (m+1) (clauseDeg cl) vs.length ≤ reserve cl D := by
    rw [hvs]; exact le_max_left _ _
  obtain ⟨τ,hr2,hans,hansB,hS2,hframe2,hi2,ho2⟩ :=
    Problem18ConcreteSolverDecisionFrame20261002.decision_run_preserving F names names_valid geoNames geoNames_valid
      (m+1) (clauseDeg cl) (reserve cl D) (SolverSize.card K) B vs σ1 hL1 hreserve
      (by rw [hvs]; omega) (by omega) (by omega)
  have hr : Run B (program cl D) σ τ (cost F cl D) := by
    simp only [program,cost]
    rw [clauseLoadCom_uniform _ F]
    simpa only [hvs,lenD] using hr0.seq (hr1.seq hr2)
  have hs0 : 0 < slots (m+1) (clauseDeg cl) vs.length (reserve cl D) := by
    unfold slots; omega
  exact ⟨τ,hr,hans,hansB,by simpa only [hvs,size] using hS2,
    (hframe2 0 hs0 (Or.inl rfl)).trans hL1.zero,
    fun bank hm hs=>Problem18P34Subfield20261003NConcreteSolverScopeAssembly.clause_caller_array_preserved cl hr bank hm hs,
    hi2.trans (hi1.trans hi0),ho2.trans (ho1.trans ho0)⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteClauseFrame
end

-- Module 1328/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClauseSandbox
section
/-!
# Sandboxed execution of a concrete eliminated clause

A clause solver is destructive in the canonical field workspace.  The bounded
component test therefore keeps an immutable copy of its coefficient workspace
in a private array, reloads it before each static clause, and retains the
clause verdict in a register.  This file proves that one such reload-and-run
step is actual IMP execution and re-establishes the exact alignment needed by
the next clause.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18ConcreteArrayBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18P34Subfield20261003NConcreteClauseFrame
open Mathproof.Problem18ConcreteSlotTransport20261002
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18FixedComponentTest20261001

noncomputable section

/-- Registers whose values identify the field layout, input cardinality and
private memory-bank extent across destructive clause calls. -/
def protectedNames (count : String) : List String :=
  [canonical.e, canonical.p, canonical.modBase, canonical.exp, names.q.WS, names.qr, count]

/-- Reload the canonical memory image, then execute the concrete clause. -/
def program {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D : Nat)
    (bank idx count : String) : Com :=
  .seq (Problem18ConcreteArrayCopy20261002.program bank canonical.mem idx count)
    (Problem18P34Subfield20261003NConcreteClauseDecision.program cl D)

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- One destructive clause call can be sandboxed by an immutable array bank.
The only syntactic side condition is that the concrete clause does not assign
the seven protected layout registers. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (bank idx count : String) (ρ σ : Env)
    (href : Slots F canonical names.q.WS (size cl D) B ρ)
    (hbase : Base F canonical B σ)
    (halign : ∀ x ∈ protectedNames count, σ.vars x = ρ.vars x)
    (hbankMem : σ.arrs bank = ρ.arrs canonical.mem)
    (hmemLen : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length)
    (hcount : σ.vars count = (σ.arrs bank).length)
    (hword : ∀ k (hk : k < (σ.arrs bank).length), (σ.arrs bank)[k] < B)
    (hbankMemName : bank ≠ canonical.mem) (hbankScratch : bank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hprotected : ∀ x ∈ protectedNames count,
      x ∉ scalarWrites (Problem18P34Subfield20261003NConcreteClauseDecision.program cl D))
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1) (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B) (hinp : σ.inp = ρ.inp) :
    ∃ τ, Run B (program cl D bank idx count) σ τ
        (12 * (σ.arrs bank).length + 6 + cost F cl D) ∧
      (τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z = 1 ↔
        (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) ∧
      τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≤ 1 ∧
      Slots F canonical names.q.WS (size cl D) B τ ∧
      (∀ x ∈ protectedNames count, τ.vars x = ρ.vars x) ∧
      τ.arrs bank = ρ.arrs canonical.mem ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hbankSize : (σ.arrs bank).length < B := by
    rw [hbankMem]
    exact href.base.memory_word
  have hdstLen : (σ.arrs canonical.mem).length = (σ.arrs bank).length := by
    rw [hmemLen, hbankMem]
  obtain ⟨σ₁, hr₁, hmem₁, harr₁, hvar₁, hin₁, hout₁⟩ :=
    copy_all bank canonical.mem idx count hbankMemName hidxCount B σ hbankSize hcount
      hdstLen hword
  have hkey₁ : ∀ x ∈ protectedNames count, σ₁.vars x = ρ.vars x := by
    intro x hx
    rw [hvar₁ x (hidx x hx).symm]
    exact halign x hx
  have hscratch₁ : σ₁.arrs canonical.scratch = σ.arrs canonical.scratch :=
    harr₁ canonical.scratch (by decide)
  have hS₁ : Slots F canonical names.q.WS (size cl D) B σ₁ := by
    apply Slots.restoreMemoryFrom href hbase
    · exact hkey₁ canonical.e (by simp [protectedNames])
    · exact hkey₁ canonical.p (by simp [protectedNames])
    · exact hkey₁ canonical.modBase (by simp [protectedNames])
    · exact hkey₁ canonical.exp (by simp [protectedNames])
    · exact hkey₁ names.q.WS (by simp [protectedNames])
    · exact hmem₁.trans hbankMem
    · exact hscratch₁
  have hval₁ : ∀ s, val F canonical names.q.WS σ₁ s =
      val F canonical names.q.WS ρ s := by
    intro s
    unfold val slice
    rw [hmem₁, hbankMem, hkey₁ names.q.WS (by simp [protectedNames])]
  have hQ₁ : σ₁.vars names.qr = SolverSize.card K := by
    rw [hkey₁ names.qr (by simp [protectedNames])]
    exact hQ
  have htape₁ : σ₁.InpBounded B := by
    simpa only [Env.InpBounded, hin₁, hinp] using htape
  obtain ⟨τ, hr₂, hans, hansB, hS₂, -, hbank₂, hin₂, hout₂⟩ :=
    run_preserving F cl D B a σ₁ hS₁ (by rw [hval₁]; exact hz) hQ₁ hQB hb
      (by intro i; rw [hval₁]; exact ha i) hwords htape₁
  have hkey₂ : ∀ x ∈ protectedNames count, τ.vars x = ρ.vars x := by
    intro x hx
    rw [(run_frame hr₂).1 x (hprotected x hx)]
    exact hkey₁ x hx
  refine ⟨τ, ?_, hans, hansB, hS₂, hkey₂, ?_, ?_, hin₂.trans hin₁, hout₂.trans hout₁⟩
  · simpa only [program, Nat.add_assoc] using hr₁.seq hr₂
  · rw [hbank₂ bank hbankMemName hbankScratch, harr₁ bank hbankMemName]
    exact hbankMem
  · exact ((run_frame hr₂).2.2.1 canonical.mem).trans
      (((run_frame hr₁).2.2.1 canonical.mem).trans hmemLen)

/-- Destructive-output variant used by a short-circuit controller.  It needs
the reference layout only on entry; after the clause it retains a valid field
base and the immutable memory bank, but deliberately imposes no scalar frame
on the clause program.  The next candidate may restore its entry layout from
its private saved scalars. -/
theorem run_unframed {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (bank idx count saved : String) (ρ σ ω : Env)
    (href : Slots F canonical names.q.WS (size cl D) B ρ)
    (hscratchBase : Base F canonical B ω)
    (hscratch : σ.arrs canonical.scratch = ω.arrs canonical.scratch)
    (halign : ∀ x ∈ protectedNames count, σ.vars x = ρ.vars x)
    (hbankMem : σ.arrs bank = ρ.arrs canonical.mem)
    (hmemLen : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length)
    (hcount : σ.vars count = (σ.arrs bank).length)
    (hword : ∀ k (hk : k < (σ.arrs bank).length), (σ.arrs bank)[k] < B)
    (hbankMemName : bank ≠ canonical.mem) (hbankScratch : bank ≠ canonical.scratch)
    (hsavedMem : saved ≠ canonical.mem) (hsavedScratch : saved ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B) (hinp : σ.inp = ρ.inp) :
    ∃ τ, Run B (program cl D bank idx count) σ τ
        (12 * (σ.arrs bank).length + 6 + cost F cl D) ∧
      (τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z = 1 ↔
        (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) ∧
      τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≤ 1 ∧
      Slots F canonical names.q.WS (size cl D) B τ ∧
      τ.arrs bank = ρ.arrs canonical.mem ∧
      τ.arrs saved = σ.arrs saved ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      τ.inp = ρ.inp ∧ τ.out = σ.out := by
  have hbankSize : (σ.arrs bank).length < B := by
    rw [hbankMem]
    exact href.base.memory_word
  have hdstLen : (σ.arrs canonical.mem).length = (σ.arrs bank).length := by
    rw [hmemLen, hbankMem]
  obtain ⟨σ₁, hr₁, hmem₁, harr₁, hvar₁, hin₁, hout₁⟩ :=
    copy_all bank canonical.mem idx count hbankMemName hidxCount B σ hbankSize hcount
      hdstLen hword
  have hkey₁ : ∀ x ∈ protectedNames count, σ₁.vars x = ρ.vars x := by
    intro x hx
    rw [hvar₁ x (hidx x hx).symm]
    exact halign x hx
  have hscratch₁ : σ₁.arrs canonical.scratch = σ.arrs canonical.scratch :=
    harr₁ canonical.scratch (by decide)
  have hS₁ : Slots F canonical names.q.WS (size cl D) B σ₁ := by
    apply Slots.restoreMemoryFrom href hscratchBase
    · exact hkey₁ canonical.e (by simp [protectedNames])
    · exact hkey₁ canonical.p (by simp [protectedNames])
    · exact hkey₁ canonical.modBase (by simp [protectedNames])
    · exact hkey₁ canonical.exp (by simp [protectedNames])
    · exact hkey₁ names.q.WS (by simp [protectedNames])
    · exact hmem₁.trans hbankMem
    · exact hscratch₁.trans hscratch
  have hval₁ : ∀ s, val F canonical names.q.WS σ₁ s =
      val F canonical names.q.WS ρ s := by
    intro s
    unfold val slice
    rw [hmem₁, hbankMem, hkey₁ names.q.WS (by simp [protectedNames])]
  have hQ₁ : σ₁.vars names.qr = SolverSize.card K := by
    rw [hkey₁ names.qr (by simp [protectedNames])]
    exact hQ
  have htape₁ : σ₁.InpBounded B := by
    simpa only [Env.InpBounded, hin₁, hinp] using htape
  obtain ⟨τ, hr₂, hans, hansB, hS₂, -, hbank₂, hin₂, hout₂⟩ :=
    run_preserving F cl D B a σ₁ hS₁ (by rw [hval₁]; exact hz) hQ₁ hQB hb
      (by intro i; rw [hval₁]; exact ha i) hwords htape₁
  refine ⟨τ, ?_, hans, hansB, hS₂, ?_, ?_, ?_, ?_, hout₂.trans hout₁⟩
  · simpa only [program, Nat.add_assoc] using hr₁.seq hr₂
  · rw [hbank₂ bank hbankMemName hbankScratch, harr₁ bank hbankMemName]
    exact hbankMem
  · rw [hbank₂ saved hsavedMem hsavedScratch, harr₁ saved hsavedMem]
  · exact ((run_frame hr₂).2.2.1 canonical.mem).trans
      (((run_frame hr₁).2.2.1 canonical.mem).trans hmemLen)
  · exact hin₂.trans (hin₁.trans hinp)

end
end Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
end

-- Module 1329/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcretePreparedClause
section
/-!
# Self-preparing concrete clause candidates

Each generated clause first reloads the seven field-layout scalars from an
immutable private bank, then restores canonical field memory and executes the
native clause solver.  The resulting candidate contract is independent of the
clause program's scalar write footprint.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcretePreparedClause
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ConcreteSolverLayout20261002

noncomputable section

def program {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D : Nat)
    (memoryBank layoutBank idx count : String) : Com :=
  .seq (Problem18ConcreteLayoutBank20261002.program layoutBank count)
    (Problem18P34Subfield20261003NConcreteClauseSandbox.program cl D memoryBank idx count)

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- Actual candidate execution from only a valid current base and the two
immutable saved banks.  No write-set premise on the generated clause remains. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (memoryBank layoutBank idx count : String) (ρ σ : Env)
    (href : Slots F canonical names.q.WS (size cl D) B ρ)
    (hbase : Base F canonical B σ)
    (hmemory : σ.arrs memoryBank = ρ.arrs canonical.mem)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hlayout : σ.arrs layoutBank = image count ρ)
    (hmemLen : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B) (hinp : σ.inp = ρ.inp) :
    ∃ τ, Run B (program cl D memoryBank layoutBank idx count) σ τ
        (22 + (12 * (σ.arrs memoryBank).length + 6 + cost F cl D)) ∧
      (τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z = 1 ↔
        (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) ∧
      τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≤ 1 ∧
      Base F canonical B τ ∧
      τ.arrs memoryBank = ρ.arrs canonical.mem ∧
      τ.arrs layoutBank = image count ρ ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      τ.inp = ρ.inp ∧ τ.out = σ.out := by
  let σ₀ := restored layoutBank count ρ σ
  obtain ⟨hr₀, halign₀, harr₀, hin₀, hout₀⟩ :=
    Problem18ConcreteLayoutBank20261002.run layoutBank count B ρ σ
      hlayout himageBound hseven hcountFresh
  have hmemory₀ : σ₀.arrs memoryBank = ρ.arrs canonical.mem := by
    rw [harr₀, hmemory]
  have hlayout₀ : σ₀.arrs layoutBank = image count ρ := by
    rw [harr₀, hlayout]
  have hmemLen₀ : (σ₀.arrs canonical.mem).length =
      (ρ.arrs canonical.mem).length := by rw [harr₀, hmemLen]
  have hcount₀ : σ₀.vars count = (σ₀.arrs memoryBank).length := by
    rw [halign₀ count (by simp [targets]), harr₀, hmemory, hrefCount]
  have hword₀ : ∀ k (hk : k < (σ₀.arrs memoryBank).length),
      (σ₀.arrs memoryBank)[k] < B := by
    intro k hk
    have heq : σ₀.arrs memoryBank = ρ.arrs canonical.mem := hmemory₀
    have hk' : k < (ρ.arrs canonical.mem).length := by simpa [heq] using hk
    simpa only [heq] using hmemoryWords k hk'
  have halign : ∀ x ∈ protectedNames count, σ₀.vars x = ρ.vars x := by
    intro x hx
    exact halign₀ x (by simpa [targets, protectedNames] using hx)
  have hscratch : σ₀.arrs canonical.scratch = σ.arrs canonical.scratch := by
    rw [harr₀]
  obtain ⟨τ, hr₁, hans, hansB, hslots, hmemoryτ, hlayoutτ,
      hmemLenτ, hinτ, houtτ⟩ :=
    Problem18P34Subfield20261003NConcreteClauseSandbox.run_unframed F cl D B a memoryBank idx
      count layoutBank ρ σ₀ σ href hbase hscratch halign hmemory₀ hmemLen₀
      hcount₀ hword₀ hmemName hmemScratch hlayoutMem hlayoutScratch hidxCount hidx
      hz hQ hQB hb ha hwords htape (hin₀.trans hinp)
  refine ⟨τ, ?_, hans, hansB, hslots.base, hmemoryτ, ?_, hmemLenτ, hinτ, ?_⟩
  · have hlen : (σ₀.arrs memoryBank).length = (σ.arrs memoryBank).length := by
      rw [harr₀]
    simpa only [program, Nat.add_assoc, hlen] using hr₀.seq hr₁
  · simpa [hlayout₀] using hlayoutτ
  · exact houtτ.trans hout₀

end
end Mathproof.Problem18P34Subfield20261003NConcretePreparedClause
end

-- Module 1330/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClauseBatch
section
/-!
# Actual static batch of eliminated clauses

This is the concrete controller for one quantifier-eliminated pattern.  Every
clause is compiled statically, reloads its private field layout, and is tested
until the first accepting clause.  The theorem executes actual IMP code and
returns exactly the disjunction used by `Problem18P34Subfield20261003Semantics.patternRun`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcretePreparedClause
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

/-- State shared between destructive clause candidates.  Scalar layout values
need not remain live because they are reloaded from `layoutBank` on entry. -/
structure Ready (F : FieldPresentation K) (B : Nat) (ρ : Env)
    (memoryBank layoutBank count : String) (σ : Env) : Prop where
  base : Base F canonical B σ
  memory : σ.arrs memoryBank = ρ.arrs canonical.mem
  layout : σ.arrs layoutBank = image count ρ
  memLength : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length
  input : σ.inp = ρ.inp

theorem Ready.setVar (F : FieldPresentation K) {B : Nat} {ρ σ : Env}
    {memoryBank layoutBank count found : String}
    (h : Ready F B ρ memoryBank layoutBank count σ)
    (hfound : found ∉ regNames canonical) (v : Nat) :
    Ready F B ρ memoryBank layoutBank count (σ.setVar found v) := by
  have hne (x : String) (hx : x ∈ scalarNames canonical) : found ≠ x := by
    intro heq
    apply hfound
    rw [heq]
    exact List.mem_append_left _ hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Mathproof.Problem18ConcreteSlotTransport20261002.Base.transport h.base
    · rw [vars_setVar, if_neg (hne canonical.e (by simp [scalarNames])).symm]
    · rw [vars_setVar, if_neg (hne canonical.p (by simp [scalarNames])).symm]
    · rw [vars_setVar, if_neg (hne canonical.modBase (by simp [scalarNames])).symm]
    · rw [vars_setVar, if_neg (hne canonical.exp (by simp [scalarNames])).symm]
    · simp
    · simp
  · simpa using h.memory
  · simpa using h.layout
  · simpa using h.memLength
  · simpa using h.input

def compile {c0 m : Nat} (D : Nat) (memoryBank layoutBank idx count : String)
    (cl : Clause (Fin (c0 + m)) Int) : Com :=
  Problem18P34Subfield20261003NConcretePreparedClause.program cl D memoryBank layoutBank idx count

def program {c0 m : Nat} (D : Nat) (memoryBank layoutBank idx count flag found : String)
    (cls : List (Clause (Fin (c0 + m)) Int)) : Com :=
  existsMappedCom (compile D memoryBank layoutBank idx count) flag found cls

variable (F : FieldPresentation K)

theorem run {c0 m : Nat} (cls : List (Clause (Fin (c0 + m)) Int))
    (D B : Nat) (a : Fin c0 → K)
    (memoryBank layoutBank idx count flag found : String) (ρ σ : Env)
    (hready : Ready F B ρ memoryBank layoutBank count σ)
    (href : ∀ cl ∈ cls, Slots F canonical names.q.WS (size cl D) B ρ)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ cl ∈ cls, ∀ p ∈ sysExprs cl,
      ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : ∀ cl ∈ cls,
      (sysExprs cl).length + (m + 1) +
        lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
        lenD (m + 1) (clauseDeg cl) +
        lenM (m + 1) (geoE (m + 1)
          (frobeniusDegree (m + 1) (clauseDeg cl))) +
        rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B)
    (hflag : flag = Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z)
    (hflagFound : flag ≠ found) (hfoundReg : found ∉ regNames canonical)
    (hfound0 : σ.vars found = 0) :
    ∃ τ, Run B (program D memoryBank layoutBank idx count flag found cls) σ τ
        (existsMappedCost
          (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D)) cls) ∧
      Ready F B ρ memoryBank layoutBank count τ ∧
      τ.vars found = (if ∃ cl ∈ cls, (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true then 1 else 0) := by
  let candidateCost : Clause (Fin (c0 + m)) Int → Nat := fun cl =>
    22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D)
  have hC : DestructiveCandidates B
      (compile D memoryBank layoutBank idx count) flag
      (Ready F B ρ memoryBank layoutBank count)
      (fun cl => (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) candidateCost cls := by
    intro cl hcl ξ hξ
    obtain ⟨υ, hr, hans, hansB, hbase, hmem, hlay, hlen, hin, -⟩ :=
      Problem18P34Subfield20261003NConcretePreparedClause.run F cl D B a memoryBank layoutBank
        idx count ρ ξ (href cl hcl) hξ.base hξ.memory hmemoryWords hξ.layout
        hξ.memLength hrefCount hmemName hmemScratch hlayoutMem hlayoutScratch
        hidxCount hidx hcountFresh hseven himageBound hz hQ hQB
        (hb cl hcl) ha (hwords cl hcl) htape hξ.input
    have hcost : 22 + (12 * (ξ.arrs memoryBank).length + 6 + cost F cl D) =
        candidateCost cl := by rw [hξ.memory]
    have hflagValue : υ.vars flag =
        (if (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true then 1 else 0) := by
      rw [hflag]
      by_cases hyes : (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true
      · rw [if_pos hyes]
        exact hans.mpr hyes
      · rw [if_neg hyes]
        have hn : υ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≠ 1 :=
          fun he => hyes (hans.mp he)
        omega
    exact ⟨υ, hcost ▸ hr, ⟨hbase, hmem, hlay, hlen, hin⟩, hflagValue⟩
  obtain ⟨τ, hr, hR, hfound⟩ := existsMappedCom_run (P := fun cl =>
      (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) (cost := candidateCost) (compile :=
      compile D memoryBank layoutBank idx count) (I :=
      Ready F B ρ memoryBank layoutBank count)
      (by omega) hflagFound
      (fun ξ hξ v => Ready.setVar F hξ hfoundReg v) cls hC σ hready hfound0
  exact ⟨τ, by simpa [program, candidateCost] using hr, hR, hfound⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
end

-- Module 1331/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcretePatternProgram
section
/-! # Actual IMP program for one fixed-component pattern -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcretePatternProgram
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001

noncomputable section

def program (n d : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) (D : Nat)
    (memoryBank layoutBank idx count clauseFlag patternFlag : String) : Com :=
  .seq (.assign patternFlag (.lit 0))
    (Problem18P34Subfield20261003NConcreteClauseBatch.program D memoryBank layoutBank idx count
      clauseFlag patternFlag (clauses (qe (template n d pat))))

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]
variable (F : FieldPresentation K)

theorem run (n d : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) (D B : Nat)
    (a : Fin (boxSize n d * boxSize n d) → K)
    (memoryBank layoutBank idx count clauseFlag patternFlag : String)
    (ρ σ : Env)
    (hready : Ready F B ρ memoryBank layoutBank count σ)
    (href : ∀ cl ∈ clauses (qe (template n d pat)),
      Slots F canonical names.q.WS (size cl D) B ρ)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ cl ∈ clauses (qe (template n d pat)), ∀ p ∈ sysExprs cl,
      ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin (boxSize n d * boxSize n d),
      val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : ∀ cl ∈ clauses (qe (template n d pat)),
      (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
        lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (geoE (pat.1 * boxSize n (cpE n d) + 1)
            (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
        rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B)
    (hclauseFlag : clauseFlag =
      Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z)
    (hflags : clauseFlag ≠ patternFlag)
    (hpatternReg : patternFlag ∉ regNames canonical) :
    ∃ τ, Run B (program n d pat D memoryBank layoutBank idx count
        clauseFlag patternFlag) σ τ
        (2 + existsMappedCost
          (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D))
          (clauses (qe (template n d pat)))) ∧
      Ready F B ρ memoryBank layoutBank count τ ∧
      τ.vars patternFlag = (if (Problem18P34Subfield20261003Semantics.patternRun n d pat a).1 = true then 1 else 0) := by
  have hzero : 0 < B := by omega
  let σ₀ := σ.setVar patternFlag 0
  have hr₀ : Run B (.assign patternFlag (.lit 0)) σ σ₀ 2 :=
    Run.assign (evalB_lit hzero)
  have hR₀ : Ready F B ρ memoryBank layoutBank count σ₀ :=
    Ready.setVar F hready hpatternReg 0
  have hflag₀ : σ₀.vars patternFlag = 0 := by simp [σ₀, vars_setVar]
  obtain ⟨τ, hr₁, hRτ, hfound⟩ :=
    Problem18P34Subfield20261003NConcreteClauseBatch.run F
      (clauses (qe (template n d pat))) D B a memoryBank layoutBank idx count
      clauseFlag patternFlag ρ σ₀ hR₀ href hmemoryWords hrefCount hmemName
      hmemScratch hlayoutMem hlayoutScratch hidxCount hidx hcountFresh hseven
      himageBound hz hQ hQB hb ha hwords htape hclauseFlag hflags hpatternReg hflag₀
  have hex : (∃ cl ∈ clauses (qe (template n d pat)),
      (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) ↔ (Problem18P34Subfield20261003Semantics.patternRun n d pat a).1 = true := by
    simp only [Problem18P34Subfield20261003Semantics.patternRun, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨cl, hcl, hc⟩
      exact ⟨(Problem18P34Subfield20261003Semantics.clauseRun cl a), ⟨cl, hcl, rfl⟩, hc⟩
    · rintro ⟨r, ⟨cl, hcl, rfl⟩, hc⟩
      exact ⟨cl, hcl, hc⟩
  refine ⟨τ, ?_, hRτ, ?_⟩
  · simpa only [program, Nat.add_assoc] using hr₀.seq hr₁
  · rw [hfound]
    congr 1
    exact propext hex

end
end Mathproof.Problem18P34Subfield20261003NConcretePatternProgram
end

-- Module 1332/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedTestProgram
section
/-! # Actual IMP controller for the complete fixed-component test -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedTestProgram
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
open Mathproof.Problem18P34Subfield20261003NConcretePatternProgram
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930

noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

def patternCost (F : FieldPresentation K) (ρ : Env) (n d D : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) : Nat :=
  2 + existsMappedCost
    (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D))
    (clauses (qe (template n d pat)))

def patternProgram (n d D : Nat) (memoryBank layoutBank idx count
    clauseFlag patternFlag : String)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) : Com :=
  Problem18P34Subfield20261003NConcretePatternProgram.program n d pat D memoryBank layoutBank
    idx count clauseFlag patternFlag

def program (n d D : Nat) (memoryBank layoutBank idx count clauseFlag
    patternFlag fixedFlag : String) : Com :=
  .seq (.assign fixedFlag (.lit 0))
    (existsMappedCom
      (patternProgram n d D memoryBank layoutBank idx count clauseFlag patternFlag)
      patternFlag fixedFlag (patterns (boxSize n (cpE n d))))

variable (F : FieldPresentation K)

theorem run (n d D B : Nat) (rows : List (DenseInput n d K))
    (memoryBank layoutBank idx count clauseFlag patternFlag fixedFlag : String)
    (ρ σ : Env)
    (hready : Ready F B ρ memoryBank layoutBank count σ)
    (href : ∀ pat ∈ patterns (boxSize n (cpE n d)),
      ∀ cl ∈ clauses (qe (template n d pat)),
        Slots F canonical names.q.WS (size cl D) B ρ)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ pat ∈ patterns (boxSize n (cpE n d)),
      ∀ cl ∈ clauses (qe (template n d pat)), ∀ p ∈ sysExprs cl,
        ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin (boxSize n d * boxSize n d),
      val F canonical names.q.WS ρ (5 + i.val) =
        flatData (rowData n d rows) i)
    (hwords : ∀ pat ∈ patterns (boxSize n (cpE n d)),
      ∀ cl ∈ clauses (qe (template n d pat)),
        (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
          lenM (pat.1 * boxSize n (cpE n d) + 1)
            (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
          lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
          lenM (pat.1 * boxSize n (cpE n d) + 1)
            (geoE (pat.1 * boxSize n (cpE n d) + 1)
              (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
          rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B)
    (hclauseFlag : clauseFlag =
      Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z)
    (hclausePattern : clauseFlag ≠ patternFlag)
    (hpatternReg : patternFlag ∉ regNames canonical)
    (hpatternFixed : patternFlag ≠ fixedFlag)
    (hfixedReg : fixedFlag ∉ regNames canonical) :
    ∃ τ, Run B (program n d D memoryBank layoutBank idx count clauseFlag
        patternFlag fixedFlag) σ τ
        (2 + existsMappedCost (patternCost F ρ n d D)
          (patterns (boxSize n (cpE n d)))) ∧
      Ready F B ρ memoryBank layoutBank count τ ∧
      τ.vars fixedFlag = (if (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 = true then 1 else 0) := by
  have hzero : 0 < B := by omega
  let σ₀ := σ.setVar fixedFlag 0
  have hr₀ : Run B (.assign fixedFlag (.lit 0)) σ σ₀ 2 :=
    Run.assign (evalB_lit hzero)
  have hR₀ : Ready F B ρ memoryBank layoutBank count σ₀ :=
    Ready.setVar F hready hfixedReg 0
  have hfixed₀ : σ₀.vars fixedFlag = 0 := by simp [σ₀, vars_setVar]
  let a := flatData (rowData n d rows)
  have hC : DestructiveCandidates B
      (patternProgram n d D memoryBank layoutBank idx count clauseFlag patternFlag)
      patternFlag (Ready F B ρ memoryBank layoutBank count)
      (fun pat => (Problem18P34Subfield20261003Semantics.patternRun n d pat a).1 = true)
      (patternCost F ρ n d D) (patterns (boxSize n (cpE n d))) := by
    intro pat hpat ξ hξ
    obtain ⟨υ, hr, hRυ, hflag⟩ :=
      Problem18P34Subfield20261003NConcretePatternProgram.run F n d pat D B a memoryBank
        layoutBank idx count clauseFlag patternFlag ρ ξ hξ
        (href pat hpat) hmemoryWords hrefCount hmemName hmemScratch hlayoutMem
        hlayoutScratch hidxCount hidx hcountFresh hseven himageBound hz hQ hQB
        (hb pat hpat) ha (hwords pat hpat) htape hclauseFlag hclausePattern hpatternReg
    exact ⟨υ, by simpa [patternProgram, patternCost] using hr, hRυ, hflag⟩
  obtain ⟨τ, hr₁, hRτ, hfound⟩ := existsMappedCom_run
    (P := fun pat => (Problem18P34Subfield20261003Semantics.patternRun n d pat a).1 = true)
    (cost := patternCost F ρ n d D)
    (compile := patternProgram n d D memoryBank layoutBank idx count
      clauseFlag patternFlag)
    (I := Ready F B ρ memoryBank layoutBank count)
    (by omega) hpatternFixed
    (fun ξ hξ v => Ready.setVar F hξ hfixedReg v)
    (patterns (boxSize n (cpE n d))) hC σ₀ hR₀ hfixed₀
  have hex : (∃ pat ∈ patterns (boxSize n (cpE n d)),
      (Problem18P34Subfield20261003Semantics.patternRun n d pat a).1 = true) ↔ (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 = true := by
    simp only [Problem18P34Subfield20261003Semantics.fixedTest, a, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨pat, hpat, hp⟩
      exact ⟨Problem18P34Subfield20261003Semantics.patternRun n d pat (flatData (rowData n d rows)),
        ⟨pat, hpat, rfl⟩, hp⟩
    · rintro ⟨r, ⟨pat, hpat, rfl⟩, hp⟩
      exact ⟨pat, hpat, hp⟩
  refine ⟨τ, ?_, hRτ, ?_⟩
  · simpa only [program, Nat.add_assoc] using hr₀.seq hr₁
  · rw [hfound]
    congr 1
    exact propext hex

end
end Mathproof.Problem18P34Subfield20261003NConcreteFixedTestProgram
end

-- Module 1335/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedDataLoader
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedDataLoader
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001 Problem18ComponentParameters20261001
open Problem18ClaudeIMPChosenPrefix20261002 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPRowGather20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ConcreteSolverNames20261002 Problem18FixedComponentTest20261001
open Problem18PolynomialCompression20261001 Problem18DenseMonomialEnumeration20260930
open Problem18EffectiveEliminationBackend20261001 Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929
noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

private def anchor_m1334 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def cn : CNames :=
  ⟨"P34.fixed.load.ct","P34.fixed.load.cc","P34.fixed.load.R",
    "P34.fixed.load.z","P34.fixed.load.ck"⟩

theorem cn_valid : cn.Valid canonical names.q := by constructor <;> decide

def fillNames : LNames :=
  ⟨"P34.fixed.fill.bank","P34.fixed.fill.xs","P34.fixed.fill.vs",
    "P34.fixed.fill.nr","P34.fixed.fill.mr","P34.fixed.fill.Nr",
    "P34.fixed.fill.Lr","P34.fixed.fill.k","P34.fixed.fill.i",
    "P34.fixed.fill.ra","P34.fixed.fill.sa","P34.fixed.fill.ci"⟩

theorem fillNames_valid : fillNames.Valid canonical names.q := by constructor <;> decide

def gatherNames : MNames :=
  ⟨"P34.fixed.gather.t","P34.fixed.gather.R",
    "P34.fixed.gather.in","P34.fixed.gather.out"⟩

theorem gatherNames_valid : gatherNames.Valid canonical names.q := by constructor <;> decide

def chosenT : String := "P34.fixed.chosen.t"
def chosenSrc : String := "P34.fixed.chosen.src"
def chosenDst : String := "P34.fixed.chosen.dst"

def setupFill (N : Nat) : Com :=
  .seq (.assign fillNames.bank (.lit 5))
    (.assign fillNames.Lr (.lit (N*N)))

def setupGather (N : Nat) : Com :=
  .seq (.assign gatherNames.R (.var cn.cc))
    (.seq (.assign gatherNames.inB (.lit (inStart N 0)))
      (.assign gatherNames.oB (.lit 5)))

/-- From the compression routine's chosen-row store, zero-pad to a square
coefficient matrix and copy the chosen prefix into slots `5,...,5+N^2-1`. -/
def program {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K] (F : FieldPresentation K) (n d : Nat) : Com :=
  let N:=boxSize n d
  .seq (setupFill N)
    (.seq (fillCom canonical names.q fillNames)
      (.seq (chosenCom (fieldMacros F) names.q cn.cc chosenT chosenSrc chosenDst)
        (.seq (setupGather N)
          (rgLoop (fieldMacros F) names.q gatherNames N (targetTbl n d d)))))

variable (F : FieldPresentation K)

def cost (n d c : Nat) : Nat :=
  let N:=boxSize n d
  4 + fillCost F.e (N*N) +
    chosenCost (fieldMacros F) names.q cn.cc chosenT chosenSrc chosenDst N c +
    6 + rgCost (fieldMacros F) gatherNames N (targetTbl n d d) c

private theorem boundedFunctions_nodup_local_m1334 :
    ∀ n d, (boundedFunctions n d).Nodup := by
  intro n
  induction n with
  | zero => intro d; simp [boundedFunctions]
  | succ n ih =>
      intro d
      rw [boundedFunctions, List.nodup_flatMap]
      constructor
      · intro a ha
        apply List.Nodup.map
        · intro f g h
          funext i
          simpa using congrFun h i.succ
        · exact ih d
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        unfold Function.onFun
        rw [List.disjoint_left]
        intro u hui huj
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hui
        obtain ⟨g, hg, heq⟩ := List.mem_map.mp huj
        have h0 := congrFun heq 0
        have hab : (List.finRange (d+1))[i] ≠ (List.finRange (d+1))[j] := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        apply hab
        apply Fin.ext
        simpa using h0.symm

private theorem boundedExponents_nodup_local_m1334 (n d : Nat) :
    (boundedExponents n d).Nodup := by
  unfold boundedExponents
  apply List.Nodup.map
  · intro f g h
    funext i
    exact congrArg (fun z => z i) h
  · exact boundedFunctions_nodup_local_m1334 n d

theorem targetRow_self (n d : Nat) (v : DenseInput n d K) : targetRow d d v=v := by
  apply Vector.ext
  intro j hj
  unfold targetRow inputCoefficient
  simp only [Vector.getElem_ofFn]
  have he := List.Nodup.idxOf_getElem (boundedExponents_nodup_local_m1334 n d) j hj
  simp [he, hj]

/-- Exact semantic loader from an already-compressed row store. Allocation is
isolated to the supplied slot extent; every data movement is actual IMP. -/
theorem run_from_compressed (n d B Sn : Nat) (rows : List (DenseInput n d K))
    (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : σ.vars names.q.N=boxSize n d)
    (hcomp : (compress rows).1=
      chosenOf (val F canonical names.q.WS σ) (boxSize n d) (σ.vars cn.cc))
    (hcount : σ.vars cn.cc ≤ boxSize n d)
    (hfit : inStart (boxSize n d) (σ.vars cn.cc) ≤ Sn)
    (hsquare : 5+boxSize n d*boxSize n d ≤ Sn)
    (hNB : boxSize n d<B) :
    ∃τ,Run B (program F n d) σ τ (cost F n d (σ.vars cn.cc)) ∧
      Slots F canonical names.q.WS Sn B τ ∧
      (∀r:Fin (boxSize n d),∀j:Fin (boxSize n d),
        val F canonical names.q.WS τ
          (5+r.val*boxSize n d+j.val)=rowData n d rows r j) ∧
      (∀i:Fin (boxSize n d*boxSize n d),
        val F canonical names.q.WS τ (5+i.val)=flatData (rowData n d rows) i) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let N:=boxSize n d
  let c:=σ.vars cn.cc
  have hNdef : N = boxSize n d := rfl
  have hcdef : c = σ.vars cn.cc := rfl
  have hSnB : Sn<B:=hS.slots_word
  have h5B : 5<B:=by omega
  have hsqB : N*N<B:=by rw [hNdef]; omega
  have hcB : c<B:=by rw [hcdef]; omega
  have hfitNc : inStart N c ≤ Sn := by simpa [hNdef, hcdef] using hfit
  have hindex (r j : Fin (boxSize n d)) : r.val*boxSize n d+j.val < boxSize n d*boxSize n d := by
    have h1:=Nat.add_lt_add_left j.isLt (r.val*boxSize n d)
    have h2:=Nat.mul_le_mul_right (boxSize n d) (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at h2
    omega
  have hq:=names_valid.q
  have hf:=fillNames_valid
  have hg:=gatherNames_valid
  have hbankS : fillNames.bank∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hbankW : fillNames.bank≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  have hLrS : fillNames.Lr∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hLrW : fillNames.Lr≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  let σ0:=(σ.setVar fillNames.bank 5).setVar fillNames.Lr (N*N)
  have hr0 : Run B (setupFill N) σ σ0 4 := by
    have h1:=Run.assign (B:=B) (σ:=σ) (x:=fillNames.bank) (evalB_lit h5B)
    have h2:=Run.assign (B:=B) (σ:=σ.setVar fillNames.bank 5)
      (x:=fillNames.Lr) (evalB_lit hsqB)
    simpa [setupFill,σ0] using h1.seq h2
  have hS0 : Slots F canonical names.q.WS Sn B σ0:=
    (hS.setVar F canonical hbankS hbankW 5).setVar F canonical hLrS hLrW (N*N)
  have hv0 (s:Nat) : val F canonical names.q.WS σ0 s=val F canonical names.q.WS σ s:=by
    dsimp [σ0];rw [val_setVar F canonical hLrW,val_setVar F canonical hbankW]
  have hb0 : σ0.vars fillNames.bank=5:=by
    simp [σ0,fillNames]
  have hL0 : σ0.vars fillNames.Lr=N*N:=by simp [σ0]
  obtain ⟨σ1,hr1,hS1,hzero,hframe1,hvars1,harr1,hi1,ho1⟩:=
    fill_run names.q fillNames
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hS0 hb0 hL0 (by omega)
  have hN1 : σ1.vars names.q.N = N := by
    rw [hvars1 names.q.N (show names.q.N ≠ fillNames.k by decide)
      (show names.q.N ≠ fillNames.ci by decide)]
    have hk : names.q.N ≠ fillNames.Lr := by decide
    have hb : names.q.N ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hN.trans hNdef.symm
  have hcc1 : σ1.vars cn.cc = c := by
    rw [hvars1 cn.cc (show cn.cc ≠ fillNames.k by decide)
      (show cn.cc ≠ fillNames.ci by decide)]
    have hk : cn.cc ≠ fillNames.Lr := by decide
    have hb : cn.cc ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hcdef.symm
  have hcN0 : c ≤ N := by simpa only [c, N] using hcount
  have hchosen1 : (compress rows).1 = chosenOf (val F canonical names.q.WS σ1) N c := by
    rw [hcomp]
    apply chosenOf_congr
    intro s hs k hk
    have hs' : s < c := by simpa only [c] using hs
    have hk' : k < N := by simpa only [N] using hk
    have hsc : stStart N s + k < inStart N c := by
      calc
        stStart N s + k < stStart N s + N := Nat.add_lt_add_left hk' _
        _ ≤ stStart N c := by unfold stStart; nlinarith
        _ ≤ inStart N c := by unfold stStart inStart rowStart; nlinarith
    rw [hframe1 _ (lt_of_lt_of_le hsc hfitNc)
      (Or.inr (by unfold stStart rowStart; omega)), ← hv0]
  obtain ⟨σ2,hr2,hS2,hrows2,hframe2,hN2,hcc2,hvars2,harr2,hi2,ho2⟩ :=
    chosen_run_canonical (F:=F) names.q hq cn.cc chosenT chosenSrc chosenDst
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | rfl <;> decide)
      (by decide) hS1 hN1 hcc1 hcN0 (by simpa only [N, c] using hfit)
  have hlen : (compress rows).1.length = c := by
    rw [hchosen1, chosenOf_length]
  let σ3 := ((σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0)).setVar gatherNames.oB 5
  have hr3 : Run B (setupGather N) σ2 σ3 6 := by
    have hR := Run.assign (B:=B) (σ:=σ2) (x:=gatherNames.R)
      (show (Expr.var cn.cc).evalB B σ2 = some c from by
        have he := evalB_var (show σ2.vars cn.cc < B by rw [hcc2]; exact hcB)
        simpa only [hcc2] using he)
    have hinB : inStart N 0 < B := by
      apply lt_of_le_of_lt (b := Sn) _ hSnB
      exact (by
        calc
          inStart N 0 ≤ inStart N c := by unfold inStart; omega
          _ ≤ Sn := hfitNc)
    have hi := Run.assign (B:=B) (σ:=σ2.setVar gatherNames.R c)
      (x:=gatherNames.inB) (evalB_lit hinB)
    have ho := Run.assign (B:=B)
      (σ:=(σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0))
      (x:=gatherNames.oB) (evalB_lit h5B)
    simpa [setupGather, σ3] using hR.seq (hi.seq ho)
  have hS3 : Slots F canonical names.q.WS Sn B σ3 := by
    refine ((hS2.setVar F canonical (hg.avoid _ (by simp [gatherNames,MNames.list]))
      (by decide) c).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) (inStart N 0)).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) 5
  have hNpos : 0 < N := by
    rw [hNdef]
    exact (by simp [boxSize, boundedExponents_length])
  have hz3 : val F canonical names.q.WS σ3 0 = 0 := by
    dsimp [σ3]
    rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
    rw [hframe2 0 (by omega) (Or.inl (by unfold inStart rowStart; omega))]
    rw [hframe1 0 (by omega) (Or.inl (by omega)), hv0]
    exact hz
  have hLd : (boundedExponents n d).length = N := by rfl
  obtain ⟨τ,hr4,hSτ,hout,hframe4,hvars4,harr4,hi4,ho4⟩ :=
    target_run (fieldMacros F) names.q gatherNames hg n d d (compress rows).1
      (B:=B) (Sn:=Sn) (iv:=inStart N 0) (ov:=5) (σ:=σ3) hS3 hz3
      (by simp [σ3, gatherNames, hlen]) (by simp [σ3, gatherNames])
      (by simp [σ3, gatherNames]) (by omega)
      (by
        rw [hlen]
        change 5 + c * N ≤ inStart N 0
        unfold inStart rowStart
        nlinarith)
      (by
        rw [hlen]
        change inStart N 0 + c * N ≤ Sn
        simpa [inStart] using hfitNc)
      (by rw [hlen]; exact hcB) (by exact hNB)
      (by exact hNB)
      (by
        intro u hu k hk
        dsimp [σ3]
        rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
          val_setVar F canonical (by decide)]
        have huC : u < c := by simpa only [hlen] using hu
        have hh := hrows2 u huC ⟨k, hk⟩
        have hget := getElem_congr_coll (c := (compress rows).1)
          (d := chosenOf (val F canonical names.q.WS σ1) N c)
          (i := u) (w := hu) hchosen1
        rw [← hget] at hh
        simpa [inStart, Nat.add_assoc] using hh)
  have hdata : ∀ r : Fin (boxSize n d), ∀ j : Fin (boxSize n d),
      val F canonical names.q.WS τ (5 + r.val * boxSize n d + j.val) =
        rowData n d rows r j := by
    intro r j
    by_cases hr : r.val < c
    · rw [hout r.val (by simpa only [hlen] using hr) j, targetRow_self]
      rw [rowData_of_lt n d rows r (by simpa only [hlen] using hr)]
    · have hidx := hindex r j
      have haddr : 5 + r.val * boxSize n d + j.val < Sn := by omega
      have houtside : 5 + (compress rows).1.length * (boundedExponents n d).length ≤
          5 + r.val * boxSize n d + j.val := by
        rw [hlen]
        calc
          5 + c * (boundedExponents n d).length ≤
              5 + r.val * (boundedExponents n d).length + j.val := by
            have hm := Nat.mul_le_mul_right (boundedExponents n d).length
              (Nat.le_of_not_gt hr)
            omega
          _ = 5 + r.val * boxSize n d + j.val := rfl
      rw [hframe4 _ haddr (Or.inr houtside)]
      dsimp [σ3]
      rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
        val_setVar F canonical (by decide)]
      rw [hframe2 _ haddr (Or.inl (by
        unfold inStart rowStart
        dsimp only [N]
        omega))]
      have hzv := hzero (r.val * N + j.val) (by simpa only [N] using hidx)
      rw [show 5 + r.val * boxSize n d + j.val = 5 + (r.val * N + j.val) by
        dsimp only [N]; omega]
      rw [hzv]
      rw [rowData_of_ge n d rows r (by simpa only [hlen] using hr)]
      simp
  refine ⟨τ, ?_, hSτ, hdata, ?_,
    hi4.trans (by simp [σ3, hi2, hi1, σ0]),
    ho4.trans (by simp [σ3, ho2, ho1, σ0])⟩
  · simpa only [program, cost, N, c, hlen, Nat.add_assoc] using
      hr0.seq (hr1.seq (hr2.seq (hr3.seq hr4)))
  · intro i
    let p := finProdFinEquiv.symm i
    have hi : i.val = p.1.val * boxSize n d + p.2.val := by
      have hh := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
      simpa [finProdFinEquiv, p, Nat.add_comm, Nat.mul_comm] using hh.symm
    change val F canonical names.q.WS τ (5 + i.val) = rowData n d rows p.1 p.2
    rw [hi]
    simpa only [Nat.add_assoc] using hdata p.1 p.2

end
end Mathproof.Problem18P34Subfield20261003NConcreteFixedDataLoader
end

