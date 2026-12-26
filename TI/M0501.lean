/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0419

@[expose] public section
set_option linter.all false

-- Module 754/1686: Mathproof.Meta.Problem18IMPFixedCoordinates20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFixedCoordinates20261001
open scoped BigOperators
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldPower20261001
open Problem18IMPFieldPowerInitialization20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPModularArithmetic20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldCalls20261001
open Problem18AllFormatRoot20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18UnitaryRootField20260930

/-- Compound-operation workspace is caller allocated, as for the matrix macros. -/
structure CoordinateNames where
  workBase : String
  savedA : String
  savedB : String
  savedOut : String

def coordinateNames : CoordinateNames :=
  ⟨"P18.workBase","P18.coord.savedA","P18.coord.savedB","P18.coord.savedOut"⟩

def workAddress (r : FieldNames) (c : CoordinateNames) (n : Nat) : Expr :=
  .add (.var c.workBase) (.mul (.lit n) (.var r.e))

def generatorExpr (r : FieldNames) : Expr :=
  .sub (.sub (.lit 1) (.sub (.var r.j) (.lit 1))) (.sub (.lit 1) (.var r.j))

def generatorCoefficients (j : Nat) : Nat := 1-(j-1)-(1-j)

def coordinateLocations (c : CoordinateNames) (j : Fin 11) : Location :=
  if j=0 then ⟨c.savedA,0⟩ else if j.val≤8 then ⟨c.workBase,j.val-1⟩
  else ⟨c.savedOut,j.val-9⟩

def coordinateProgram : List (Instruction (Fin 11)) :=
  [⟨.power,1,1,2⟩,⟨.power,0,0,3⟩,⟨.point .sub,1,2,4⟩,
   ⟨.point .sub,0,3,5⟩,⟨.inverse,4,4,6⟩,⟨.multiply,5,6,7⟩,
   ⟨.multiply,7,1,8⟩,⟨.point .sub,0,8,9⟩,⟨.point .copy,7,7,10⟩]

theorem coordinateProgram_valid : ∀i∈coordinateProgram,i.Valid := by
  simp [coordinateProgram,Instruction.Valid]

theorem generatorCoefficients_eq (j : Nat) :
    generatorCoefficients j=if j=1 then 1 else 0 := by
  unfold generatorCoefficients
  split_ifs <;> omega

variable {K : Type} [Field K] [Fintype K]

theorem unitary_degree_two_le (F : FieldPresentation K) {q : Nat} (d : UnitaryFieldData (K:=K) q) :
    2≤F.e := by
  by_contra hn
  have he:F.e=1:=by have hp:=F.degree_pos; omega
  have hi (i : Fin F.e):i.val=0:=by have hh:=i.isLt; omega
  apply presentation_generator_not_fixed F d.automorphism d.nontrivial
  calc
    d.automorphism F.generator =
        d.automorphism (∑ i : Fin F.e, ((F.coordinate F.generator i).val : K)*F.generator^i.val) :=
      congrArg d.automorphism (F.coordinate_spec F.generator)
    _ = ∑ i : Fin F.e, ((F.coordinate F.generator i).val : K)*F.generator^i.val := by simp [hi]
    _ = F.generator := (F.coordinate_spec F.generator).symm

theorem generatorCoefficients_decode (F : FieldPresentation K) (he : 2≤F.e) :
    Problem18IMPFieldPresentation20261001.decode F (fun i=>generatorCoefficients i.val)=F.generator := by
  unfold Problem18IMPFieldPresentation20261001.decode
  let one:Fin F.e:=⟨1,by omega⟩
  rw [Finset.sum_eq_single one]
  · simp [generatorCoefficients_eq,one]
  · intro i hi hne
    have hh:i.val≠1:=by intro hh; exact hne (Fin.ext hh)
    simp [generatorCoefficients_eq,hh]
  · simp

theorem raw_formula_coordinates (F : FieldPresentation K) {q : Nat}
    (d : UnitaryFieldData (K:=K) q) (x : K) :
    (x-((x-x^q)*(F.generator-F.generator^q)⁻¹)*F.generator,
      (x-x^q)*(F.generator-F.generator^q)⁻¹)=
    (((rootCoordinates F d x).1:K),((rootCoordinates F d x).2:K)) := by
  simp only [root_coordinateA_formula,root_coordinateB_formula,div_eq_mul_inv]

theorem coordinateProgram_values (q : Nat) (v : Fin 11→K) :
    (programValue q coordinateProgram v 9,programValue q coordinateProgram v 10)=
      (v 0-((v 0-v 0^q)*(v 1-v 1^q)⁻¹)*v 1,(v 0-v 0^q)*(v 1-v 1^q)⁻¹) := by
  simp [coordinateProgram,programValue,Instruction.value,Primitive.value,
    Problem18IMPFieldPresentation20261001.fieldValue,Function.update_apply]

def generatorState (σ : Env) : Env :=
  pointState σ (finishNames canonical) generatorCoefficients (σ.vars canonical.e)

theorem generator_run {B : Nat} (F : FieldPresentation K) (σ : Env)
    (h : ValidMemory F B σ) (ho : Fits F σ (σ.vars canonical.outBase)) :
    Run B (storeLoop (finishNames canonical) (generatorExpr canonical)) σ (generatorState σ)
      (100*(F.e+1)) := by
  have heB : σ.vars canonical.e<B:=by rw [h.degree]; exact h.degree_word
  have h1 : 1<B := by have hp:=F.prime.two_le; have hh:=h.arithmetic_word; nlinarith
  have hr:=storeLoop_run (finishNames canonical) (generatorExpr canonical)
    (B:=B) σ generatorCoefficients (by decide) (by decide) heB h.memory_word
    (by change σ.vars canonical.outBase+σ.vars canonical.e ≤ _; rw [h.degree]; exact ho) (by
      intro j hj
      let τ:=pointState σ (finishNames canonical) generatorCoefficients j
      have hv : τ.vars canonical.j=j := by simp [τ,pointState,finishNames]
      have hjB : j<B := hj.trans heB
      have hx : (Expr.var canonical.j).evalB B τ=some j := by
        simpa only [hv] using evalB_var (σ:=τ) (x:=canonical.j) (by rw [hv]; exact hjB)
      have hone : (Expr.lit 1).evalB B τ=some 1 := evalB_lit h1
      have hleft:=evalB_bin (op:=Bop.sub) hx hone (by change j-1<B; omega)
      have hright:=evalB_bin (op:=Bop.sub) hone hx (by change 1-j<B; omega)
      have hmid:=evalB_bin (op:=Bop.sub) hone hleft (by change 1-(j-1)<B; omega)
      exact evalB_bin (op:=Bop.sub) hmid hright (by change 1-(j-1)-(1-j)<B; omega))
  apply hr.mono
  simp only [finishNames,generatorExpr,Expr.size,h.degree]
  omega

theorem generator_state_correct {B : Nat} (F : FieldPresentation K) (σ : Env)
    (h : ValidMemory F B σ) (ho : Fits F σ (σ.vars canonical.outBase))
    (he : 2≤F.e) (hom : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.modBase)) :
    ValidMemory F B (generatorState σ) ∧
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F (generatorState σ) canonical
          (σ.vars canonical.outBase))=F.generator ∧
      MemoryFrame F.e canonical σ (generatorState σ) ∧ Preserves σ (generatorState σ) := by
  have hc : Problem18IMPFieldPresentation20261001.slice F (generatorState σ) canonical
      (σ.vars canonical.outBase)=(fun i=>generatorCoefficients i.val) := by
    funext i
    have hh:=writeValues_inside (σ.arrs canonical.mem) (σ.vars canonical.outBase)
      (σ.vars canonical.e) i.val generatorCoefficients
      (by rw [h.degree]; exact ho) (by simpa only [h.degree] using i.isLt)
    simpa [generatorState,pointState,finishNames,Problem18IMPFieldPresentation20261001.slice] using hh
  have hcan : Problem18IMPFieldPresentation20261001.Canonical F
      (Problem18IMPFieldPresentation20261001.slice F (generatorState σ) canonical (σ.vars canonical.outBase)) := by
    rw [hc]
    intro i
    change generatorCoefficients i.val<F.p
    rw [generatorCoefficients_eq]
    split_ifs <;> have hp:=F.prime.two_le <;> omega
  have hm : MemoryFrame F.e canonical σ (generatorState σ) := by
    intro j hj hsep
    apply pointState_read_preserved (finishNames canonical) σ generatorCoefficients
      (σ.vars canonical.e) j canonical.mem hj
    right
    simpa only [finishNames,h.degree] using hsep
  have hf : Preserves σ (generatorState σ) := by
    refine ⟨?_,?_,?_,rfl,rfl⟩
    · intro x hx
      have hxj : x≠canonical.j := by intro hh; subst x; exact hx (by simp [scratchRegisters])
      simp [generatorState,pointState,finishNames,hxj]
    · intro arr hm hs
      simp [generatorState,pointState,finishNames,hm]
    · intro arr
      simp [generatorState,pointState_array_length]
  exact ⟨h.after hf hm hcan hom,by rw [hc]; exact generatorCoefficients_decode F he,hm,hf⟩

theorem coordinateLocations_safe (j : Fin 11) : (coordinateLocations coordinateNames j).Safe := by
  fin_cases j <;> unfold Location.Safe <;> decide

def savedState (σ : Env) : Env :=
  ((σ.setVar coordinateNames.savedA (σ.vars canonical.aBase)).setVar coordinateNames.savedB
    (σ.vars canonical.bBase)).setVar coordinateNames.savedOut (σ.vars canonical.outBase)

def preparedState (σ : Env) : Env :=
  (savedState σ).setVar canonical.outBase (σ.vars coordinateNames.workBase)

def prepareRoutine : Com :=
  .seq (.assign coordinateNames.savedA (.var canonical.aBase)) <|
  .seq (.assign coordinateNames.savedB (.var canonical.bBase)) <|
  .seq (.assign coordinateNames.savedOut (.var canonical.outBase)) <|
    .assign canonical.outBase (workAddress canonical coordinateNames 0)

theorem prepared_valid {B : Nat} (F : FieldPresentation K) (σ : Env) (h : ValidMemory F B σ) :
    ValidMemory F B (preparedState σ) := by
  refine {
    degree:=?_,prime:=?_,arithmetic_word:=h.arithmetic_word,inverse_word:=h.inverse_word,
    memory_word:=h.memory_word,scratch_word:=h.scratch_word,scratch_fit:=h.scratch_fit,
    modulus_fit:=?_,modulus_value:=?_,coefficients:=h.coefficients }
  · simpa [preparedState,savedState,coordinateNames,canonical] using h.degree
  · simpa [preparedState,savedState,coordinateNames,canonical] using h.prime
  · simpa [preparedState,savedState,coordinateNames,canonical] using h.modulus_fit
  · intro i
    simpa [sourceCoeff,preparedState,savedState,coordinateNames,canonical] using h.modulus_value i

theorem prepare_run {B : Nat} (F : FieldPresentation K) (σ : Env)
    (h : ValidMemory F B σ)
    (hl : Layout F (coordinateLocations coordinateNames) (preparedState σ))
    (hb : σ.vars canonical.bBase<B) : Run B prepareRoutine σ (preparedState σ) 30 := by
  have hfa:=hl.fits 0
  have hfo:=hl.fits 9
  have hfw:=hl.fits 1
  simp [Fits,coordinateLocations,preparedState,savedState,Location.address,
    coordinateNames,canonical] at hfa hfo hfw
  have ha : σ.vars canonical.aBase<B:=
    lt_of_le_of_lt (Nat.le_add_right _ _) (hfa.trans_lt h.memory_word)
  have ho : σ.vars canonical.outBase<B:=
    lt_of_le_of_lt (Nat.le_add_right _ _) (hfo.trans_lt h.memory_word)
  have hw : σ.vars coordinateNames.workBase<B:=
    lt_of_le_of_lt (Nat.le_add_right _ _) (hfw.trans_lt h.memory_word)
  have h1:=Run.assign (x:=coordinateNames.savedA) (evalB_var ha)
  let σ1:=σ.setVar coordinateNames.savedA (σ.vars canonical.aBase)
  let σ2:=σ1.setVar coordinateNames.savedB (σ.vars canonical.bBase)
  have hb1 : (Expr.var canonical.bBase).evalB B σ1=some (σ.vars canonical.bBase) := by
    simpa [σ1,coordinateNames,canonical] using (evalB_var (σ:=σ1) (x:=canonical.bBase)
      (by simpa [σ1,coordinateNames,canonical] using hb))
  have ho2 : (Expr.var canonical.outBase).evalB B σ2=some (σ.vars canonical.outBase) := by
    simpa [σ2,σ1,coordinateNames,canonical] using (evalB_var (σ:=σ2) (x:=canonical.outBase)
      (by simpa [σ2,σ1,coordinateNames,canonical] using ho))
  have heval : (workAddress canonical coordinateNames 0).evalB B (savedState σ)=some (σ.vars coordinateNames.workBase) := by
    have he : (savedState σ).vars canonical.e<B:=by simpa [savedState,coordinateNames,canonical] using (show σ.vars canonical.e<B by rw [h.degree]; exact h.degree_word)
    have hv : (Expr.var coordinateNames.workBase).evalB B (savedState σ)=some (σ.vars coordinateNames.workBase) := by
      simpa [savedState,coordinateNames,canonical] using (evalB_var (σ:=savedState σ) (x:=coordinateNames.workBase)
        (by simpa [savedState,coordinateNames,canonical] using hw))
    have hz : 0<B := by omega
    have hm:=evalB_bin (op:=Bop.mul) (evalB_lit hz) (evalB_var he)
      (by change 0*(savedState σ).vars canonical.e<B; omega)
    simpa only [workAddress,Bop.apply,zero_mul,add_zero] using evalB_bin (op:=Bop.add) hv hm
      (by change σ.vars coordinateNames.workBase+0*(savedState σ).vars canonical.e<B; omega)
  have hr:=h1.seq ((Run.assign (x:=coordinateNames.savedB) hb1).seq
    ((Run.assign (x:=coordinateNames.savedOut) ho2).seq (Run.assign (x:=canonical.outBase) heval)))
  exact hr.mono (by simp [Expr.size,workAddress])

theorem coordinateProgram_cost (F : FieldPresentation K) (q : Nat) (c : CoordinateNames) :
    programCost (coordinateLocations c) F q coordinateProgram=
      200000*(F.e+1)^2*(q.size+1)+1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)+
      20000*(F.e+1)^2+4000*(F.e+1)+163 := by
  simp [coordinateProgram,programCost,Instruction.cost,Primitive.cost,coordinateLocations,
    Location.expr,Expr.size]
  ring

def coordinateCore : Com :=
  .seq (storeLoop (finishNames canonical) (generatorExpr canonical))
    (programCode (coordinateLocations coordinateNames) coordinateProgram)

theorem coordinateCore_correct {B : Nat} (F : FieldPresentation K) {q : Nat}
    (d : UnitaryFieldData (K:=K) q) (σ : Env) (h : ValidMemory F B σ)
    (hl : Layout F (coordinateLocations coordinateNames) (preparedState σ))
    (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B coordinateCore (preparedState σ) τ
        (100*(F.e+1)+programCost (coordinateLocations coordinateNames) F q coordinateProgram) ∧
      ValidMemory F B τ ∧ CallPreserves (preparedState σ) τ ∧
      (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.outBase)),
       Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.outBase+F.e)))=
      (((rootCoordinates F d (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase)))).1:K),
       ((rootCoordinates F d (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase)))).2:K)) ∧
      OutsideFrame F (coordinateLocations coordinateNames) (preparedState σ) τ ∧
      Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.aBase)=
        Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase) := by
  let ξ:=preparedState σ
  let loc:=coordinateLocations coordinateNames
  have hξ:=prepared_valid F σ h
  have hw : (loc 1).address ξ=ξ.vars canonical.outBase := by
    simp [loc,ξ,coordinateLocations,Location.address,preparedState,savedState,coordinateNames,canonical]
  have hmod : Disjoint F (ξ.vars canonical.outBase) (ξ.vars canonical.modBase) := by
    rw [←hw]; exact hl.modulus 1
  have hfit : Fits F ξ (ξ.vars canonical.outBase) := by rw [←hw]; exact hl.fits 1
  have hr:=generator_run F ξ hξ hfit
  obtain ⟨hγ,htheta,hmem,hframe⟩:=generator_state_correct F ξ hξ hfit (unitary_degree_two_le F d) hmod
  have hgf:=preserves_toCall hframe
  let γ:=generatorState ξ
  let v : Fin 11→K:=fun i=>Problem18IMPFieldPresentation20261001.decode F
    (Problem18IMPFieldPresentation20261001.slice F γ canonical ((loc i).address γ))
  have hqξ : ξ.vars canonical.exp=q := by simpa [ξ,preparedState,savedState,coordinateNames,canonical] using hq
  have hqγ : γ.vars canonical.exp=q := (hgf.1 _ (by decide)).trans hqξ
  obtain ⟨τ,hr',hτ,hlτ,hv,hf,houtside⟩:=program_run coordinateProgram coordinateProgram_valid hγ
    (hl.preserved hgf) (v:=v) (fun _=>rfl) (by rw [hqγ]; exact hqB)
  have hv1 : v 1=F.generator := by
    dsimp [v]
    rw [(loc 1).address_preserved (hl.safe 1) hgf,hw]
    exact htheta
  have hv0 : v 0=Problem18IMPFieldPresentation20261001.decode F
      (Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase)) := by
    have hs : Problem18IMPFieldPresentation20261001.slice F γ canonical ((loc 0).address γ)=
        Problem18IMPFieldPresentation20261001.slice F ξ canonical ((loc 0).address ξ) := by
      rw [(loc 0).address_preserved (hl.safe 0) hgf]
      funext j
      apply hmem
      · have hh : (loc 0).address ξ+F.e ≤ (ξ.arrs canonical.mem).length := hl.fits 0
        have hj:=j.isLt
        change (loc 0).address ξ+j.val<(ξ.arrs canonical.mem).length
        omega
      · have hd : Disjoint F ((loc 1).address ξ) ((loc 0).address ξ) := hl.disjoint 1 0 (by decide)
        rw [hw] at hd
        have hj:=j.isLt
        change (loc 0).address ξ+j.val<ξ.vars canonical.outBase ∨
          ξ.vars canonical.outBase+F.e ≤ (loc 0).address ξ+j.val
        rcases hd with hd|hd <;> omega
    dsimp [v]
    rw [hs]
    have ha : (loc 0).address ξ=σ.vars canonical.aBase := by
      simp [loc,ξ,coordinateLocations,Location.address,preparedState,savedState,coordinateNames,canonical]
    rw [ha]
    rfl
  have hfull:=hgf.trans hf
  have ho9 : (loc 9).address τ=σ.vars canonical.outBase := by
    rw [(loc 9).address_preserved (hl.safe 9) hfull]
    simp [loc,ξ,coordinateLocations,Location.address,preparedState,savedState,coordinateNames,canonical]
  have ho10 : (loc 10).address τ=σ.vars canonical.outBase+F.e := by
    rw [(loc 10).address_preserved (hl.safe 10) hfull]
    have he:=h.degree
    simpa [loc,ξ,coordinateLocations,Location.address,preparedState,savedState,coordinateNames,canonical] using
      congrArg (σ.vars canonical.outBase+·) he
  rw [hqγ] at hr' hv
  have hwhole : OutsideFrame F loc ξ τ := by
    intro j hj hd
    apply (houtside j (by rw [hgf.2.2.1]; exact hj) ?_).trans
      (hmem j hj (by rw [←hw]; exact hd 1))
    intro i
    rw [(loc i).address_preserved (hl.safe i) hgf]
    exact hd i
  have ha0ξ : (loc 0).address ξ=σ.vars canonical.aBase := by
    simp [loc,ξ,coordinateLocations,Location.address,preparedState,savedState,coordinateNames,canonical]
  have ha0τ : (loc 0).address τ=σ.vars canonical.aBase :=
    ((loc 0).address_preserved (hl.safe 0) hfull).trans ha0ξ
  have hinput : Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.aBase)=
      Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase) := by
    apply (Problem18IMPFieldPresentation20261001.decode_injective F
      (hτ.slice_canonical _ (by rw [←ha0τ]; exact hlτ.fits 0))
      (h.slice_canonical _ (by have hh:=hl.fits 0; rw [ha0ξ] at hh; exact hh))).mp
    have hh:=hv 0
    rw [ha0τ] at hh
    simpa [coordinateProgram,programValue,Instruction.value,Function.update_apply,hv0] using hh
  refine ⟨τ,hr.seq hr',hτ,hfull,?_,hwhole,hinput⟩
  have h9:=hv 9
  have h10:=hv 10
  rw [ho9] at h9
  rw [ho10] at h10
  rw [h9,h10,coordinateProgram_values,hv0,hv1]
  exact raw_formula_coordinates F d _

def restoreRoutine : Com :=
  call canonical (.var coordinateNames.savedA) (.var coordinateNames.savedB)
    (.var coordinateNames.savedOut) .skip

def coordinateRoutine : Com := .seq prepareRoutine (.seq coordinateCore restoreRoutine)

def coordinateClobbers : List String :=
  scratchRegisters++[coordinateNames.savedA,coordinateNames.savedB,coordinateNames.savedOut]

def CoordinatePreserves (σ τ : Env) : Prop :=
  (∀x,x∉coordinateClobbers → τ.vars x=σ.vars x) ∧
  (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
  (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

def coordinateCost (F : FieldPresentation K) (q : Nat) : Nat :=
  30+(100*(F.e+1)+programCost (coordinateLocations coordinateNames) F q coordinateProgram+7)

/-- Complete static coordinate conversion, including saved/restored caller argument registers. -/
theorem coordinateRoutine_correct {B : Nat} (F : FieldPresentation K) {q : Nat}
    (d : UnitaryFieldData (K:=K) q) (σ : Env) (h : ValidMemory F B σ)
    (hl : Layout F (coordinateLocations coordinateNames) (preparedState σ))
    (hargs : ∀x∈[canonical.aBase,canonical.bBase,canonical.outBase],σ.vars x<B)
    (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B coordinateRoutine σ τ (coordinateCost F q) ∧ ValidMemory F B τ ∧
      (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.outBase)),
       Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.outBase+F.e)))=
      (((rootCoordinates F d (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase)))).1:K),
       ((rootCoordinates F d (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase)))).2:K)) ∧
      (∀x∈[canonical.aBase,canonical.bBase,canonical.outBase],τ.vars x=σ.vars x) ∧
      OutsideFrame F (coordinateLocations coordinateNames) (preparedState σ) τ ∧
      Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.aBase)=
        Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase) ∧
      CoordinatePreserves σ τ := by
  have hp:=prepare_run F σ h hl (hargs canonical.bBase (by simp))
  obtain ⟨ξ,hr,hξ,hf,hval,hmem,hinput⟩:=coordinateCore_correct F d σ h hl hq hqB
  have hsa : ξ.vars coordinateNames.savedA=σ.vars canonical.aBase := by
    rw [hf.1 _ (by decide)]
    simp [preparedState,savedState,coordinateNames,canonical]
  have hsb : ξ.vars coordinateNames.savedB=σ.vars canonical.bBase := by
    rw [hf.1 _ (by decide)]
    simp [preparedState,savedState,coordinateNames,canonical]
  have hso : ξ.vars coordinateNames.savedOut=σ.vars canonical.outBase := by
    rw [hf.1 _ (by decide)]
    simp [preparedState,savedState,coordinateNames,canonical]
  have hea : (Expr.var coordinateNames.savedA).evalB B ξ=some (σ.vars canonical.aBase) := by
    simpa only [hsa] using evalB_var (σ:=ξ) (x:=coordinateNames.savedA)
      (by rw [hsa]; exact hargs canonical.aBase (by simp))
  have heb : (Expr.var coordinateNames.savedB).evalB B (ξ.setVar canonical.aBase (σ.vars canonical.aBase))=
      some (σ.vars canonical.bBase) := by
    have hh : (ξ.setVar canonical.aBase (σ.vars canonical.aBase)).vars coordinateNames.savedB=σ.vars canonical.bBase := by
      simpa [canonical,coordinateNames] using hsb
    simpa only [hh] using evalB_var (σ:=ξ.setVar canonical.aBase (σ.vars canonical.aBase))
      (x:=coordinateNames.savedB) (by rw [hh]; exact hargs canonical.bBase (by simp))
  have heo : (Expr.var coordinateNames.savedOut).evalB B
      ((ξ.setVar canonical.aBase (σ.vars canonical.aBase)).setVar canonical.bBase (σ.vars canonical.bBase))=
      some (σ.vars canonical.outBase) := by
    have hh : ((ξ.setVar canonical.aBase (σ.vars canonical.aBase)).setVar canonical.bBase
        (σ.vars canonical.bBase)).vars coordinateNames.savedOut=σ.vars canonical.outBase := by
      simpa [canonical,coordinateNames] using hso
    simpa only [hh] using evalB_var
      (σ:=(ξ.setVar canonical.aBase (σ.vars canonical.aBase)).setVar canonical.bBase (σ.vars canonical.bBase))
      (x:=coordinateNames.savedOut) (by rw [hh]; exact hargs canonical.outBase (by simp))
  have hrestore:=install_run canonical _ _ _ hea heb heo
  let τ:=arguments canonical ξ (σ.vars canonical.aBase) (σ.vars canonical.bBase) (σ.vars canonical.outBase)
  have hargframe : ∀x∈[canonical.aBase,canonical.bBase,canonical.outBase],τ.vars x=σ.vars x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [τ,arguments,canonical]
  refine ⟨τ,hp.seq (hr.seq hrestore),validMemory_arguments hξ _ _ _,hval,hargframe,hmem,hinput,?_,hf.2⟩
  intro x hx
  by_cases ha : x=canonical.aBase
  · subst x; exact hargframe _ (by simp)
  by_cases hb : x=canonical.bBase
  · subst x; exact hargframe _ (by simp)
  by_cases ho : x=canonical.outBase
  · subst x; exact hargframe _ (by simp)
  simp only [coordinateClobbers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  have hcall : x∉callRegisters := by
    simp only [callRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨hx.1,ha,hb,ho⟩
  change (arguments canonical ξ _ _ _).vars x=σ.vars x
  rw [arguments_vars canonical ξ _ _ _ x ha hb ho,hf.1 x hcall]
  simp [preparedState,savedState,ho,hx.2.1,hx.2.2.1,hx.2.2.2]

theorem coordinateCost_formula (F : FieldPresentation K) (q : Nat) :
    coordinateCost F q=
      200000*(F.e+1)^2*(q.size+1)+1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)+
      20000*(F.e+1)^2+4100*(F.e+1)+200 := by
  rw [coordinateCost,coordinateProgram_cost]
  ring

/-- The complete coordinate macro changes only its output pair and eight caller workspace blocks. -/
theorem coordinate_mem_preserved {B : Nat} (F : FieldPresentation K) (σ τ : Env)
    (h : ValidMemory F B σ)
    (hm : OutsideFrame F (coordinateLocations coordinateNames) (preparedState σ) τ)
    (hi : Problem18IMPFieldPresentation20261001.slice F τ canonical (σ.vars canonical.aBase)=
      Problem18IMPFieldPresentation20261001.slice F σ canonical (σ.vars canonical.aBase))
    (j : Nat) (hj : j<(σ.arrs canonical.mem).length)
    (hw : j<σ.vars coordinateNames.workBase ∨ σ.vars coordinateNames.workBase+8*F.e ≤ j)
    (ho : j<σ.vars canonical.outBase ∨ σ.vars canonical.outBase+2*F.e ≤ j) :
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0 := by
  by_cases ha : σ.vars canonical.aBase ≤ j ∧ j<σ.vars canonical.aBase+F.e
  · have hk : j-σ.vars canonical.aBase<F.e:=by omega
    have hh:=congrFun hi ⟨j-σ.vars canonical.aBase,hk⟩
    change (τ.arrs canonical.mem).getD (σ.vars canonical.aBase+(j-σ.vars canonical.aBase)) 0=
      (σ.arrs canonical.mem).getD (σ.vars canonical.aBase+(j-σ.vars canonical.aBase)) 0 at hh
    simpa only [Nat.add_sub_of_le ha.1] using hh
  · apply hm j hj
    intro i
    have he : σ.vars "P18.e"=F.e:=h.degree
    change j<σ.vars "P18.workBase" ∨ σ.vars "P18.workBase"+8*F.e ≤ j at hw
    change j<σ.vars "P18.outBase" ∨ σ.vars "P18.outBase"+2*F.e ≤ j at ho
    change ¬(σ.vars "P18.aBase" ≤ j ∧ j<σ.vars "P18.aBase"+F.e) at ha
    fin_cases i <;>
      simp [coordinateLocations,Location.address,preparedState,savedState,coordinateNames,canonical,he] <;> omega

end Mathproof.Problem18IMPFixedCoordinates20261001
end

-- Module 755/1686: Mathproof.Meta.Problem18IMPFieldCompilerLayout20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldCompilerLayout20261001
open Lax13Proofs.Imp Lax13Proofs.Compile
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldEquality20261001 Problem18IMPFieldMultiplication20261001
open Problem18IMPFieldPower20261001 Problem18IMPFieldPowerInitialization20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFixedCoordinates20261001 Problem18IMPFieldCalls20261001
open Problem18IMPModularArithmetic20261001

/-- One literal finite compiler layout for all field and coordinate macros. -/
def fieldLayout : Lax13Proofs.Compile.Layout :=
  ⟨scalarNames canonical ++ callWrites canonical ++
    [(cardNames canonical).out,(cardNames canonical).index,
      coordinateNames.savedA,coordinateNames.savedB,coordinateNames.savedOut,coordinateNames.workBase],
    [canonical.mem,canonical.scratch],32⟩

theorem point_ok (op : PointOp) : Com.Ok fieldLayout (pointRoutine canonical op) := by
  cases op <;>
    simp [fieldLayout,scalarNames,callWrites,cardNames,innerNames,coordinateNames,canonical,
      pointRoutine,pointBody,pointExpr,address,modExpr,Com.Ok,Cond.Ok,Expr.Ok,condExpr,
      Expr.add,Expr.sub,Expr.mul,Expr.div]

theorem multiplication_ok : Com.Ok fieldLayout (mulRoutine canonical) := by
  simp [fieldLayout,scalarNames,callWrites,cardNames,innerNames,coordinateNames,canonical,
    mulRoutine,mulCore,initAccumulator,hornerIteration,hornerExpr,hornerArithmetic,shiftExpr,storeLoop,storeBody,workNames,finishNames,
    Com.Ok,Cond.Ok,Expr.Ok,condExpr,Expr.add,Expr.sub,Expr.mul,Expr.div,modExpr,address]

theorem equality_ok : Com.Ok fieldLayout (eqRoutine canonical) := by
  simp [fieldLayout,scalarNames,callWrites,cardNames,innerNames,coordinateNames,canonical,
    eqRoutine,eqBody,Com.Ok,Cond.Ok,Expr.Ok,condExpr,Expr.add,Expr.sub,Expr.mul,Expr.div,address]

theorem power_ok : Com.Ok fieldLayout (powRoutine canonical) := by
  simp [fieldLayout,scalarNames,callWrites,cardNames,innerNames,coordinateNames,canonical,
    powRoutine,powerCore,initializePower,bufferStore,powerBody,multiplyInto,copyInto,callSetup,
    mulCore,initAccumulator,hornerIteration,hornerExpr,hornerArithmetic,shiftExpr,storeLoop,storeBody,workNames,finishNames,
    copyRoutine,pointRoutine,pointBody,pointExpr,address,buffer,modExpr,
    Com.Ok,Cond.Ok,Expr.Ok,condExpr,Expr.add,Expr.sub,Expr.mul,Expr.div]

theorem inverse_ok : Com.Ok fieldLayout (invRoutine canonical) := by
  simp [fieldLayout,scalarNames,callWrites,cardNames,innerNames,coordinateNames,canonical,
    invRoutine,powerCore,initializePower,bufferStore,powerBody,multiplyInto,copyInto,callSetup,
    mulCore,initAccumulator,hornerIteration,hornerExpr,hornerArithmetic,shiftExpr,storeLoop,storeBody,workNames,finishNames,
    copyRoutine,pointRoutine,pointBody,pointExpr,address,buffer,modExpr,
    Problem18IMPNaturalPower20261001.naturalPowerRoutine,Problem18IMPNaturalPower20261001.body,
    Com.Ok,Cond.Ok,Expr.Ok,condExpr,Expr.add,Expr.sub,Expr.mul,Expr.div]

theorem primitive_ok (op : Primitive) : Com.Ok fieldLayout op.code := by
  cases op with
  | point op=>exact point_ok op
  | multiply=>exact multiplication_ok
  | power=>exact power_ok
  | inverse=>exact inverse_ok

theorem coordinate_ok : Com.Ok fieldLayout coordinateRoutine := by
  simp [coordinateRoutine,prepareRoutine,coordinateCore,restoreRoutine,programCode,coordinateProgram,
    Instruction.code,Primitive.code,call,coordinateLocations,Location.expr,workAddress,generatorExpr,
    fieldLayout,scalarNames,callWrites,cardNames,innerNames,coordinateNames,canonical,
    invRoutine,powRoutine,powerCore,initializePower,bufferStore,powerBody,multiplyInto,copyInto,callSetup,
    mulRoutine,mulCore,initAccumulator,hornerIteration,hornerExpr,hornerArithmetic,shiftExpr,
    storeLoop,storeBody,workNames,finishNames,copyRoutine,pointRoutine,pointBody,pointExpr,address,buffer,modExpr,
    Problem18IMPNaturalPower20261001.naturalPowerRoutine,Problem18IMPNaturalPower20261001.body,
    Com.Ok,Cond.Ok,Expr.Ok,condExpr,Expr.add,Expr.sub,Expr.mul,Expr.div]

end Mathproof.Problem18IMPFieldCompilerLayout20261001
end

-- Module 756/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeFieldMacrosInstance20261001
section
/-! # Field macros from the implementing lane's routines, part 1

The point routines (copy/add/neg/sub), the Horner multiplication and the equality test of the
implementing lane (VERIFIED modules `Problem18IMPFieldAddition/Multiplication*/Equality/Presentation`)
satisfy the macro specifications of `Problem18ClaudeFieldMacros20261001` for the canonical names.
The caller obligation `MacroInput` implies each routine's own input predicate, and each routine's
explicit final state gives the frame.  Powering and inversion are part 2.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18ClaudeFieldMacrosInstance20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldAddition20261001
open Mathproof.Problem18IMPFieldEquality20261001
open Mathproof.Problem18IMPFieldMultiplication20261001
open Mathproof.Problem18IMPFieldMultiplicationLoop20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-! ## List bookkeeping -/

theorem list_eq_of_getD (l₁ l₂ : List Nat) (hlen : l₁.length = l₂.length)
    (h : ∀ j, j < l₁.length → l₁.getD j 0 = l₂.getD j 0) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro j h1 h2
  have := h j h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  simpa using this

/-- Two runs of the same command from the same state end in the same state. -/
theorem Run.eq_of_runs {B K₁ K₂ : Nat} {c : Com} {σ τ₁ τ₂ : Env}
    (h₁ : Run B c σ τ₁ K₁) (h₂ : Run B c σ τ₂ K₂) : τ₁ = τ₂ := by
  obtain ⟨k₁, -, hb₁⟩ := h₁.bigStep
  obtain ⟨k₂, -, hb₂⟩ := h₂.bigStep
  exact (BigStep.unique hb₁ hb₂).1

/-! ## Name facts for the canonical names -/

theorem canonical_nodup : (scalarNames canonical).Nodup := canonical_valid.1

theorem canonical_mem_ne_scratch : canonical.mem ≠ canonical.scratch := canonical_valid.2

theorem canonical_names_ne_i :
    ∀ x ∈ [canonical.p, canonical.e, canonical.aBase, canonical.bBase, canonical.outBase],
      x ≠ canonical.i := by
  decide

theorem canonical_i_ne_flag : canonical.i ≠ canonical.flag := by decide

theorem canonical_regs_ne :
    ∀ x ∈ [canonical.p, canonical.e, canonical.aBase, canonical.bBase],
      x ≠ canonical.i ∧ x ≠ canonical.flag := by
  decide

/-! ## From the macro obligation to the routines' inputs -/

theorem e_lt {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) : σ.vars canonical.e < B := by
  rw [h.degree]
  have h1 := h.scratch_fit
  have h2 := h.scratch_word
  omega

theorem p_pos {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) : 0 < σ.vars canonical.p := by
  rw [h.prime]; exact F.prime.pos

theorem arith {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    (σ.vars canonical.p + 1) ^ 2 < B := by
  rw [h.prime]; exact h.arithmetic_word

theorem coeffA {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    ∀ j < σ.vars canonical.e, (σ.arrs canonical.mem).getD (σ.vars canonical.aBase + j) 0 < σ.vars canonical.p := by
  intro j hj
  rw [h.degree] at hj
  rw [h.prime]
  exact h.first_canonical ⟨j, hj⟩

theorem coeffB {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    ∀ j < σ.vars canonical.e, (σ.arrs canonical.mem).getD (σ.vars canonical.bBase + j) 0 < σ.vars canonical.p := by
  intro j hj
  rw [h.degree] at hj
  rw [h.prime]
  exact h.second_canonical ⟨j, hj⟩

theorem coeffMod {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    ∀ j < σ.vars canonical.e, (σ.arrs canonical.mem).getD (σ.vars canonical.modBase + j) 0 < σ.vars canonical.p := by
  intro j hj
  rw [h.degree] at hj
  rw [h.prime, h.modulus_value ⟨j, hj⟩]
  exact (F.modulus ⟨j, hj⟩).isLt

theorem toPointInput {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    PointInput F canonical B σ where
  degree := h.degree
  prime := h.prime
  names := canonical_names_ne_i
  degree_word := e_lt F h
  arithmetic_word := arith F h
  memory_word := h.memory_word
  first_fits := by rw [h.degree]; exact h.first_fit
  second_fits := by rw [h.degree]; exact h.second_fit
  output_fits := by rw [h.degree]; exact h.output_fit
  first_disjoint := by rw [h.degree]; exact h.first_disjoint
  second_disjoint := by rw [h.degree]; exact h.second_disjoint
  first_canonical := h.first_canonical
  second_canonical := h.second_canonical

theorem toMulInput {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    MulInput canonical canonical.mem B σ where
  scalar_names := canonical_nodup
  degree_pos := by rw [h.degree]; exact F.degree_pos
  arithmetic_word := arith F h
  memory_word := h.memory_word
  modulus_word := h.memory_word
  scratch_word := h.scratch_word
  scratch_fit := by rw [h.degree]; have := h.scratch_fit; omega
  first_fit := by rw [h.degree]; exact h.first_fit
  second_fit := by rw [h.degree]; exact h.second_fit
  modulus_fit := by rw [h.degree]; have := h.modulus_fit; omega
  output_fit := by rw [h.degree]; exact h.output_fit
  first_separate := Or.inl canonical_mem_ne_scratch
  second_separate := Or.inl canonical_mem_ne_scratch
  modulus_separate := Or.inl canonical_mem_ne_scratch
  output_separate := Or.inl canonical_mem_ne_scratch
  coefficients := fun j hj => ⟨coeffA F h j hj, coeffB F h j hj, coeffMod F h j hj⟩

theorem modulus_source {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    ∀ i : Fin F.e, sourceCoeff σ canonical.mem canonical.modBase i.val = (F.modulus i).val :=
  fun i => h.modulus_value i

/-! ## The point macros -/

theorem clobbered_i : canonical.i ∈ clobbered canonical := by simp [clobbered]

theorem pointSpec (op : PointOp) :
    BinarySpec F canonical (pointRoutine canonical op) (fieldValue op) (1000 * (F.e + 1)) := by
  intro B σ h
  have hin := toPointInput F h
  obtain ⟨τ, hrun, hval, hcan, hvars, harrs, hinp, hout⟩ := pointRoutine_correct F canonical op σ hin
  -- the explicit final state
  have hrun' := pointRoutine_run canonical op σ canonical_names_ne_i (p_pos F h) (e_lt F h) (arith F h)
    h.memory_word hin.first_fits hin.second_fits hin.output_fits hin.first_disjoint hin.second_disjoint
    (fun j hj => ⟨coeffA F h j hj, coeffB F h j hj⟩)
  have hτ : τ = pointState σ canonical (resultValues σ canonical op) (σ.vars canonical.e) :=
    Run.eq_of_runs hrun hrun'
  refine ⟨τ, hrun, hval, hcan, ?_⟩
  refine ⟨fun x hx => hvars x (fun hxi => hx (hxi ▸ clobbered_i)),
    fun a ha _ => harrs a ha, ?_, ?_, ?_, hinp, hout⟩
  · rw [hτ]; simp [pointState, writeValues_length]
  · rw [harrs _ canonical_mem_ne_scratch.symm]
  · intro j hj hside
    rw [hτ]
    simp only [pointState, if_true]
    rw [writeValues_outside _ _ _ _ _ hj (by rw [h.degree]; exact hside)]

/-! ## Multiplication -/

theorem mulSpec :
    BinarySpec F canonical (mulCore canonical canonical.mem) (fun x y => x * y) (10000 * (F.e + 1) ^ 2) := by
  intro B σ h
  have hin := toMulInput F h
  obtain ⟨hrun, hval, hcan⟩ := mulCore_field_correct F canonical canonical.mem σ hin h.degree h.prime
    (modulus_source F h)
  refine ⟨completed canonical canonical.mem σ, hrun, hval, hcan, ?_⟩
  have hnd := canonical_nodup
  refine ⟨?_, ?_, completed_lengths _ _ _ _, completed_lengths _ _ _ _, ?_, ?_, ?_⟩
  · intro x hx
    simp only [clobbered, List.mem_append, List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil] at hx
    obtain ⟨⟨hi, hj, hk, hv, -, -⟩, -⟩ := hx
    exact completed_vars canonical canonical.mem σ x hi hv hk hj
  · intro a ha hs
    apply list_eq_of_getD _ _ (completed_lengths _ _ _ _)
    intro j hj
    rw [completed_lengths] at hj
    exact completed_read_preserved hin a j hj (Or.inl hs) (Or.inl ha)
  · intro j hj hside
    exact completed_read_preserved hin canonical.mem j hj (Or.inl canonical_mem_ne_scratch)
      (Or.inr (by rw [h.degree]; exact hside))
  · exact (run_frame hrun).2.2.2.1 (by
      simp [noRead, mulCore, initAccumulator, hornerIteration, hornerExpr, hornerArithmetic, shiftExpr,
        storeLoop, storeBody, workNames, finishNames])
  · exact (run_frame hrun).2.2.2.2 (by
      simp [Com.NoWrite, mulCore, initAccumulator, hornerIteration, hornerExpr, hornerArithmetic, shiftExpr,
        storeLoop, storeBody, workNames, finishNames])

/-! ## Equality -/

theorem eqSpec : EqSpec F canonical (eqRoutine canonical) (1000 * (F.e + 1)) := by
  intro B σ h
  have hrun := eqRoutine_run canonical σ canonical_i_ne_flag canonical_regs_ne (e_lt F h) (arith F h)
    h.memory_word (by rw [h.degree]; exact h.first_fit) (by rw [h.degree]; exact h.second_fit)
    (fun j hj => ⟨coeffA F h j hj, coeffB F h j hj⟩)
  rw [h.degree] at hrun
  refine ⟨eqState σ canonical F.e, hrun, ?_, ?_⟩
  · -- flag ↔ slices equal ↔ decoded values equal
    have hiff : (∀ j < F.e, entryA σ canonical j = entryB σ canonical j) ↔
        decode F (slice F σ canonical (σ.vars canonical.aBase)) =
          decode F (slice F σ canonical (σ.vars canonical.bBase)) := by
      rw [decode_injective F h.first_canonical h.second_canonical]
      constructor
      · intro hall; funext i; exact hall i.val i.isLt
      · intro heq j hj; exact congrFun heq ⟨j, hj⟩
    have hflag := eqState_flag σ canonical F.e
    by_cases hd : decode F (slice F σ canonical (σ.vars canonical.aBase)) =
        decode F (slice F σ canonical (σ.vars canonical.bBase))
    · rw [if_pos hd]; exact hflag.mpr (hiff.mpr hd)
    · rw [if_neg hd]
      have h0 : (eqState σ canonical F.e).vars canonical.flag = 0 ∨
          (eqState σ canonical F.e).vars canonical.flag = 1 := by
        simp only [eqState, Env.setVar, if_true]
        split_ifs <;> simp
      rcases h0 with h0 | h0
      · exact h0
      · exact absurd (hiff.mp (hflag.mp h0)) hd
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro x hx
    simp only [clobbered, List.mem_append, List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil] at hx
    obtain ⟨⟨hi, -, -, -, -, hf⟩, -⟩ := hx
    simp [eqState, Env.setVar, hi, hf]

end Mathproof.Problem18ClaudeFieldMacrosInstance20261001
end

-- Module 757/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeFieldMacrosInstancePow20261001
section
/-! # Field macros from the implementing lane's routines, part 2: powering and inversion

`powRoutine`/`invRoutine` (VERIFIED `Problem18IMPFieldPower*`) satisfy `PowSpec`/`BinarySpec` for the
canonical names: the memory frame is the lane's `MemoryFrame`, and the register frame follows from the
syntactic write set of the routines, which lies inside the interface's extended clobber list.  The
eight macros are then packaged as `fieldMacros F : FieldMacros F canonical`, with the layout
well-formedness from `Problem18IMPFieldCompilerLayout20261001`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldAddition20261001
open Mathproof.Problem18IMPFieldEquality20261001
open Mathproof.Problem18IMPFieldMultiplication20261001
open Mathproof.Problem18IMPFieldMultiplicationLoop20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18IMPFieldPower20261001
open Mathproof.Problem18IMPFieldPowerInitialization20261001
open Mathproof.Problem18IMPFieldCompilerLayout20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstance20261001

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-! ## Syntactic write sets of the routines -/

theorem pow_scalarWrites_sub :
    ∀ x ∈ scalarWrites (powRoutine canonical), x ∈ clobbered canonical := by
  decide

theorem inv_scalarWrites_sub :
    ∀ x ∈ scalarWrites (invRoutine canonical), x ∈ clobbered canonical := by
  decide

theorem pow_arrayWrites_sub :
    ∀ a ∈ arrayWrites (powRoutine canonical), a = canonical.mem ∨ a = canonical.scratch := by
  decide

theorem inv_arrayWrites_sub :
    ∀ a ∈ arrayWrites (invRoutine canonical), a = canonical.mem ∨ a = canonical.scratch := by
  decide

theorem pow_noRead : noRead (powRoutine canonical) := by
  simp [noRead, powRoutine, powerCore, initializePower, bufferStore, powerBody, multiplyInto,
    copyInto, callSetup, mulCore, initAccumulator, hornerIteration, storeLoop, storeBody,
    copyRoutine, pointRoutine, pointBody]

theorem pow_noWrite : (powRoutine canonical).NoWrite := by
  simp [Com.NoWrite, powRoutine, powerCore, initializePower, bufferStore, powerBody, multiplyInto,
    copyInto, callSetup, mulCore, initAccumulator, hornerIteration, storeLoop, storeBody,
    copyRoutine, pointRoutine, pointBody]

theorem inv_noRead : noRead (invRoutine canonical) := by
  simp [noRead, invRoutine, powerCore, initializePower, bufferStore, powerBody, multiplyInto,
    copyInto, callSetup, mulCore, initAccumulator, hornerIteration, storeLoop, storeBody,
    copyRoutine, pointRoutine, pointBody, Problem18IMPNaturalPower20261001.naturalPowerRoutine,
    Problem18IMPNaturalPower20261001.body]

theorem inv_noWrite : (invRoutine canonical).NoWrite := by
  simp [Com.NoWrite, invRoutine, powerCore, initializePower, bufferStore, powerBody, multiplyInto,
    copyInto, callSetup, mulCore, initAccumulator, hornerIteration, storeLoop, storeBody,
    copyRoutine, pointRoutine, pointBody, Problem18IMPNaturalPower20261001.naturalPowerRoutine,
    Problem18IMPNaturalPower20261001.body]

/-! ## The macro obligation implies the lane's power input -/

theorem toPowerInput {B : Nat} {σ : Env} (h : MacroInput F canonical B σ) :
    PowerInput F canonical B σ where
  degree := h.degree
  prime := h.prime
  separate := canonical_mem_ne_scratch
  outer_names := canonical_nodup
  inner_names := canonical_innerNames
  private_names := canonical_privateNames
  arithmetic_word := h.arithmetic_word
  memory_word := h.memory_word
  scratch_word := h.scratch_word
  scratch_fit := by have := h.scratch_fit; omega
  modulus_fit := by have := h.modulus_fit; omega
  modulus_value := fun i => h.modulus_value i
  first_fit := h.first_fit
  first_canonical := fun i => h.first_canonical i
  output_fit := h.output_fit

/-! ## Frames from the lane's conclusions -/

theorem frame_of_run {B cost : Nat} {c : Com} {σ τ : Env} (h : MacroInput F canonical B σ)
    (hrun : Run B c σ τ cost)
    (hsc : ∀ x ∈ scalarWrites c, x ∈ clobbered canonical)
    (har : ∀ a ∈ arrayWrites c, a = canonical.mem ∨ a = canonical.scratch)
    (hnr : noRead c) (hnw : c.NoWrite)
    (hmem : MemoryFrame F.e canonical σ τ) : MacroFrame F canonical σ τ := by
  obtain ⟨hv, ha, hl, hi, ho⟩ := run_frame hrun
  refine ⟨?_, ?_, hl _, hl _, ?_, hi hnr, ho hnw⟩
  · intro x hx
    exact hv x (fun hmem => hx (hsc x hmem))
  · intro a ha1 ha2
    exact ha a (fun hmem => by rcases har a hmem with h1 | h1 <;> contradiction)
  · intro j hj hside
    exact hmem j hj hside

/-! ## Powering and inversion -/

theorem powSpec : PowSpec F canonical (powRoutine canonical)
    (fun m => 100000 * (F.e + 1) ^ 2 * (m.size + 1)) := by
  intro B σ h
  obtain ⟨τ, hrun, hval, hcan, hmem⟩ := powRoutine_correct (toPowerInput F h) h.exp_word
  exact ⟨τ, hrun, hval, hcan, frame_of_run F h hrun pow_scalarWrites_sub pow_arrayWrites_sub
    pow_noRead pow_noWrite hmem⟩

theorem card_out_ne_index : (cardNames canonical).out ≠ (cardNames canonical).index := by decide

theorem invSpec : BinarySpec F canonical (invRoutine canonical) (fun x _ => x⁻¹)
    (1000000 * (F.e + 1) ^ 2 * (F.e * (F.p.size + 1) + 1)) := by
  intro B σ h
  obtain ⟨τ, hrun, hval, hcan, hmem⟩ := invRoutine_correct (toPowerInput F h) canonical_cardPrivate
    card_out_ne_index h.inverse_word
  exact ⟨τ, hrun, hval, hcan, frame_of_run F h hrun inv_scalarWrites_sub inv_arrayWrites_sub
    inv_noRead inv_noWrite hmem⟩

/-! ## The package -/

theorem costPow_mono (m m' : Nat) (h : m ≤ m') :
    100000 * (F.e + 1) ^ 2 * (m.size + 1) ≤ 100000 * (F.e + 1) ^ 2 * (m'.size + 1) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.size_le_size h) 1)

/-- The eight field macros of the implementing lane, as an instance of the interface. -/
noncomputable def fieldMacros : FieldMacros F canonical where
  layout := fieldLayout
  copy := pointRoutine canonical .copy
  add := pointRoutine canonical .add
  neg := pointRoutine canonical .neg
  sub := pointRoutine canonical .sub
  mul := mulCore canonical canonical.mem
  inv := invRoutine canonical
  pow := powRoutine canonical
  eq := eqRoutine canonical
  costPoint := 1000 * (F.e + 1)
  costMul := 10000 * (F.e + 1) ^ 2
  costInv := 1000000 * (F.e + 1) ^ 2 * (F.e * (F.p.size + 1) + 1)
  costPow := fun m => 100000 * (F.e + 1) ^ 2 * (m.size + 1)
  costEq := 1000 * (F.e + 1)
  copy_spec := pointSpec F .copy
  add_spec := pointSpec F .add
  neg_spec := pointSpec F .neg
  sub_spec := pointSpec F .sub
  mul_spec := mulSpec F
  inv_spec := invSpec F
  pow_spec := powSpec F
  eq_spec := eqSpec F
  copy_ok := point_ok .copy
  add_ok := point_ok .add
  neg_ok := point_ok .neg
  sub_ok := point_ok .sub
  mul_ok := multiplication_ok
  inv_ok := inverse_ok
  pow_ok := power_ok
  eq_ok := equality_ok
  costPow_mono := costPow_mono F

end Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
end

-- Module 765/1686: Mathproof.Meta.Problem18IMPMatrixDot20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPMatrixDot20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001 Problem18IMPMatrixMultiplyAdd20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

def acc : String := "P18.matrix.accumulator"
def prod : String := "P18.matrix.product"
def next : String := "P18.matrix.nextAccumulator"
def index : String := "P18.matrix.k"
def count : String := "P18.inner"
def baseA : String := "P18.matrix.vectorA"
def baseB : String := "P18.matrix.vectorB"
def strideA : String := "P18.matrix.strideA"
def strideB : String := "P18.matrix.strideB"

/-- Fixed code: multiply two inputs, add to the accumulator, then copy the
result back. Only three caller-owned coefficient slices are writable. -/
def accumulateCode (a b : Expr) : Com :=
  .seq (code a b acc prod next)
    (call canonical (.var next) (.var next) (.var acc) (Primitive.point .copy).code)

def addressExpr (base stride : String) : Expr :=
  .add (.var base) (.mul (.var canonical.e) (.mul (.var index) (.var stride)))

def address (σ : Env) (base stride : String) (i : Nat) : Nat :=
  σ.vars base+F.e*(i*σ.vars stride)

def body : Com := .seq (accumulateCode (addressExpr baseA strideA) (addressExpr baseB strideB))
  (.assign index (.add (.var index) (.lit 1)))

def routine : Com := .seq (zeroCode acc)
  (.seq (.assign index (.lit 0)) (.while (.lt (.var index) (.var count)) body))

theorem validMemory_setVar {B : Nat} {σ : Env} (h : ValidMemory F B σ)
    (x : String) (v : Nat) (he : canonical.e≠x) (hp : canonical.p≠x)
    (hm : canonical.modBase≠x) : ValidMemory F B (σ.setVar x v) := by
  refine { h with degree:=?_,prime:=?_,modulus_fit:=?_,modulus_value:=?_ }
  · simpa [Env.setVar,he] using h.degree
  · simpa [Env.setVar,hp] using h.prime
  · simpa [Env.setVar,hm] using h.modulus_fit
  · intro i
    simpa [Problem18IMPFieldMultiplication20261001.sourceCoeff,Env.setVar,hm] using h.modulus_value i

theorem addressExpr_eval {B : Nat} {σ : Env} (h : ValidMemory F B σ)
    (base stride : String) (hb : σ.vars base<B) (hs : σ.vars stride<B)
    (hi : σ.vars index<B) (hf : Fits F σ (address F σ base stride (σ.vars index))) :
    (addressExpr base stride).evalB B σ=some (address F σ base stride (σ.vars index)) := by
  have ha : address F σ base stride (σ.vars index)<B :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (hf.trans_lt h.memory_word)
  have hm : F.e*(σ.vars index*σ.vars stride)<B := by unfold address at ha; omega
  have ht : σ.vars index*σ.vars stride<B := by have he:=F.degree_pos; nlinarith
  have hex : σ.vars canonical.e<B := by rw [h.degree]; exact h.degree_word
  have hx:=evalB_bin (op:=Bop.mul) (evalB_var hi) (evalB_var hs)
    (by change σ.vars index*σ.vars stride<B; exact ht)
  have hy:=evalB_bin (op:=Bop.mul) (evalB_var hex) hx
    (by change σ.vars canonical.e*(σ.vars index*σ.vars stride)<B; rw [h.degree]; exact hm)
  simpa only [addressExpr,address,h.degree,Bop.apply] using
    evalB_bin (op:=Bop.add) (evalB_var hb) hy
      (by change σ.vars base+σ.vars canonical.e*(σ.vars index*σ.vars stride)<B
          rw [h.degree]; exact ha)

/-- One real accumulation step, with no assumed arithmetic execution. -/
theorem accumulate_run (a b : Expr) {B av bv : Nat} {σ : Env}
    (h : ValidMemory F B σ)
    (hea : a.evalB B σ=some av)
    (heb : b.evalB B (σ.setVar canonical.aBase av)=some bv)
    (ha : Fits F σ av) (hb : Fits F σ bv)
    (hc : Fits F σ (σ.vars acc)) (hp : Fits F σ (σ.vars prod))
    (hn : Fits F σ (σ.vars next))
    (hpa : Disjoint F (σ.vars prod) av) (hpb : Disjoint F (σ.vars prod) bv)
    (hcp : Disjoint F (σ.vars acc) (σ.vars prod))
    (hpn : Disjoint F (σ.vars next) (σ.vars prod))
    (hcn : Disjoint F (σ.vars next) (σ.vars acc))
    (hcm : Disjoint F (σ.vars acc) (σ.vars canonical.modBase))
    (hpm : Disjoint F (σ.vars prod) (σ.vars canonical.modBase))
    (hnm : Disjoint F (σ.vars next) (σ.vars canonical.modBase))
    (hex : σ.vars canonical.exp<B) :
    ∃τ,Run B (accumulateCode a b) σ τ
        (3+a.size+b.size+1+10000*(F.e+1)^2+12+2000*(F.e+1)) ∧
      ValidMemory F B τ ∧ CallPreserves σ τ ∧
      decode F (slice F τ canonical (σ.vars acc))=
        decode F (slice F σ canonical (σ.vars acc))+
          decode F (slice F σ canonical av)*decode F (slice F σ canonical bv) ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars acc ∨ σ.vars acc+F.e≤j) →
        (j<σ.vars prod ∨ σ.vars prod+F.e≤j) →
        (j<σ.vars next ∨ σ.vars next+F.e≤j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) := by
  obtain ⟨ξ,hr,hξ,hf,hv,hm⟩:=code_run F a b acc prod next h
    (by decide) hea heb ha hb hc hp hn hpa hpb hcp hpm hcn hpn hnm hex
  have ec : ξ.vars acc=σ.vars acc:=hf.1 _ (by decide)
  have en : ξ.vars next=σ.vars next:=hf.1 _ (by decide)
  have em : ξ.vars canonical.modBase=σ.vars canonical.modBase:=hf.1 _ (by decide)
  have eq : ξ.vars canonical.exp=σ.vars canonical.exp:=hf.1 _ (by decide)
  have hnξ : Fits F ξ (σ.vars next) := by unfold Fits; rw [hf.2.2.1]; exact hn
  have hcξ : Fits F ξ (σ.vars acc) := by unfold Fits; rw [hf.2.2.1]; exact hc
  have wn : ξ.vars next<B := by rw [en]; exact lt_of_le_of_lt (Nat.le_add_right _ _) (hn.trans_lt h.memory_word)
  have wc : ξ.vars acc<B := by rw [ec]; exact lt_of_le_of_lt (Nat.le_add_right _ _) (hc.trans_lt h.memory_word)
  have hnval : (Expr.var next).evalB B ξ=some (σ.vars next) := by
    simpa only [en] using (evalB_var wn : (Expr.var next).evalB B ξ=some (ξ.vars next))
  have hbval : (Expr.var next).evalB B (ξ.setVar canonical.aBase (σ.vars next))=some (σ.vars next) := by
    simpa [Expr.evalB,next,canonical] using hnval
  have hcval : (Expr.var acc).evalB B
      ((ξ.setVar canonical.aBase (σ.vars next)).setVar canonical.bBase (σ.vars next))=some (σ.vars acc) := by
    have hc0 : (Expr.var acc).evalB B ξ=some (σ.vars acc) := by
      simpa only [ec] using (evalB_var wc : (Expr.var acc).evalB B ξ=some (ξ.vars acc))
    simpa [Expr.evalB,acc,canonical] using hc0
  have hnc : Disjoint F (σ.vars acc) (σ.vars next):=hcn.symm
  obtain ⟨τ,hr',hτ,hv',hm',hf'⟩:=dynamic_call_run F (.point .copy)
    (.var next) (.var next) (.var acc) hξ hnval hbval hcval hnξ hnξ hcξ hnc hnc
    (by rw [em]; exact hcm) (by rw [eq]; exact hex)
  refine ⟨τ,?_,hτ,hf.trans hf',?_,?_⟩
  · apply (hr.seq hr').mono
    simp only [Primitive.cost,Expr.size]
    omega
  · simpa only [Primitive.value,fieldValue,hv] using hv'
  · intro j hj hcj hpj hnj
    exact (hm' j (by rw [hf.2.2.1]; exact hj) hcj).trans (hm j hj hpj hnj)

/-- The caller supplies actual allocated slices and word bounds, never an
operation implementation or a solver. The two read vectors may overlap. -/
structure Input (B : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  words : ∀x∈[count,baseA,baseB,strideA,strideB],σ.vars x<B
  exponent : σ.vars canonical.exp<B
  buffers : ∀x∈[acc,prod,next],Fits F σ (σ.vars x)
  separated : Disjoint F (σ.vars acc) (σ.vars prod) ∧
    Disjoint F (σ.vars next) (σ.vars prod) ∧ Disjoint F (σ.vars next) (σ.vars acc)
  modulus : ∀x∈[acc,prod,next],Disjoint F (σ.vars x) (σ.vars canonical.modBase)
  leftFits : ∀i<σ.vars count,Fits F σ (address F σ baseA strideA i)
  rightFits : ∀i<σ.vars count,Fits F σ (address F σ baseB strideB i)
  leftSeparate : ∀i<σ.vars count,∀x∈[acc,prod,next],
    Disjoint F (σ.vars x) (address F σ baseA strideA i)
  rightSeparate : ∀i<σ.vars count,∀x∈[acc,prod,next],
    Disjoint F (σ.vars x) (address F σ baseB strideB i)

def Outside (σ : Env) (j : Nat) : Prop :=
  ∀x∈[acc,prod,next],j<σ.vars x ∨ σ.vars x+F.e≤j

def MemoryFrame (σ τ : Env) : Prop :=
  ∀j<(σ.arrs canonical.mem).length,Outside F σ j →
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0

def Frame (σ τ : Env) : Prop :=
  (∀x,x≠index → x∉callRegisters → τ.vars x=σ.vars x) ∧
  (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
  (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

theorem frame_refl (σ : Env) : Frame σ σ :=
  ⟨fun _ _ _=>rfl,fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩

theorem frame_trans {σ τ ξ : Env} (h : Frame σ τ) (h' : Frame τ ξ) : Frame σ ξ := by
  exact ⟨fun x hx hs=>(h'.1 x hx hs).trans (h.1 x hx hs),
    fun a hm hs=>(h'.2.1 a hm hs).trans (h.2.1 a hm hs),
    fun a=>(h'.2.2.1 a).trans (h.2.2.1 a),
    h'.2.2.2.1.trans h.2.2.2.1,h'.2.2.2.2.trans h.2.2.2.2⟩

theorem frame_of_call {σ τ : Env} (h : CallPreserves σ τ) : Frame σ τ :=
  ⟨fun x _ hx=>h.1 x hx,h.2⟩

theorem frame_setIndex (σ : Env) (i : Nat) : Frame σ (σ.setVar index i) := by
  refine ⟨?_,fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩
  intro x hx _
  simp [Env.setVar,hx]

theorem frame_register {σ τ : Env} (h : Frame σ τ) (x : String)
    (hx : x∈[acc,prod,next,count,baseA,baseB,strideA,strideB,canonical.modBase,canonical.exp]) :
    τ.vars x=σ.vars x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact h.1 _ (by decide) (by decide)

theorem memoryFrame_read {σ τ : Env} (hm : MemoryFrame F σ τ) (a : Nat)
    (ha : Fits F σ a) (hs : ∀x∈[acc,prod,next],Disjoint F (σ.vars x) a) :
    slice F τ canonical a=slice F σ canonical a := by
  funext i
  apply hm
  · have hi:=i.isLt; unfold Fits at ha; omega
  · intro x hx
    have hh:=hs x hx; have hi:=i.isLt
    rcases hh with hh|hh <;> omega

def term (σ : Env) (i : Nat) : K :=
  decode F (slice F σ canonical (address F σ baseA strideA i))*
    decode F (slice F σ canonical (address F σ baseB strideB i))

structure Invariant (B : Nat) (σ τ : Env) : Prop where
  valid : ValidMemory F B τ
  frame : Frame σ τ
  memory : MemoryFrame F σ τ
  progress : τ.vars index≤σ.vars count
  value : decode F (slice F τ canonical (σ.vars acc))=
    decode F (slice F σ canonical (σ.vars acc))+∑i∈Finset.range (τ.vars index),term F σ i

/-- A complete iteration invariant for the literal multiply/add/copy program. -/
theorem body_run {B : Nat} {σ ρ : Env} (h : Input F B σ) (hρ : Invariant F B σ ρ)
    (hi : ρ.vars index<σ.vars count) :
    ∃τ, Run B body ρ τ (34+10000*(F.e+1)^2+2000*(F.e+1)) ∧
      Invariant F B σ τ ∧ τ.vars index=ρ.vars index+1 := by
  have regs := frame_register hρ.frame
  have ea : address F ρ baseA strideA (ρ.vars index)=address F σ baseA strideA (ρ.vars index) := by
    simp only [address,regs baseA (by simp),regs strideA (by simp)]
  have eb : address F ρ baseB strideB (ρ.vars index)=address F σ baseB strideB (ρ.vars index) := by
    simp only [address,regs baseB (by simp),regs strideB (by simp)]
  have hleft : Fits F ρ (address F σ baseA strideA (ρ.vars index)) := by
    unfold Fits; rw [hρ.frame.2.2.1]; exact h.leftFits _ hi
  have hright : Fits F ρ (address F σ baseB strideB (ρ.vars index)) := by
    unfold Fits; rw [hρ.frame.2.2.1]; exact h.rightFits _ hi
  have hf (x:String) (hx:x∈[acc,prod,next]) : Fits F ρ (ρ.vars x) := by
    unfold Fits; rw [regs x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto),hρ.frame.2.2.1]; exact h.buffers x hx
  have wi : ρ.vars index<B:=hi.trans (h.words count (by simp))
  have heA : (addressExpr baseA strideA).evalB B ρ=
      some (address F σ baseA strideA (ρ.vars index)) := by
    rw [←ea]
    apply addressExpr_eval F hρ.valid
    · rw [regs baseA (by simp)]; exact h.words baseA (by simp)
    · rw [regs strideA (by simp)]; exact h.words strideA (by simp)
    · exact wi
    · rw [ea]; exact hleft
  have heB0 : (addressExpr baseB strideB).evalB B ρ=
      some (address F σ baseB strideB (ρ.vars index)) := by
    rw [←eb]
    apply addressExpr_eval F hρ.valid
    · rw [regs baseB (by simp)]; exact h.words baseB (by simp)
    · rw [regs strideB (by simp)]; exact h.words strideB (by simp)
    · exact wi
    · rw [eb]; exact hright
  have heB : (addressExpr baseB strideB).evalB B
      (ρ.setVar canonical.aBase (address F σ baseA strideA (ρ.vars index)))=
      some (address F σ baseB strideB (ρ.vars index)) := by
    simpa [addressExpr,Expr.evalB,baseB,strideB,index,canonical] using heB0
  have sep (x:String) (hx:x∈[acc,prod,next]) := h.modulus x hx
  obtain ⟨ξ,hr,hξ,hfr,hv,hm⟩:=accumulate_run F
    (addressExpr baseA strideA) (addressExpr baseB strideB) hρ.valid heA heB hleft hright
    (hf acc (by simp)) (hf prod (by simp)) (hf next (by simp))
    (by rw [regs prod (by simp)]; exact h.leftSeparate _ hi prod (by simp))
    (by rw [regs prod (by simp)]; exact h.rightSeparate _ hi prod (by simp))
    (by rw [regs acc (by simp),regs prod (by simp)]; exact h.separated.1)
    (by rw [regs next (by simp),regs prod (by simp)]; exact h.separated.2.1)
    (by rw [regs next (by simp),regs acc (by simp)]; exact h.separated.2.2)
    (by rw [regs acc (by simp),regs canonical.modBase (by simp)]; exact sep acc (by simp))
    (by rw [regs prod (by simp),regs canonical.modBase (by simp)]; exact sep prod (by simp))
    (by rw [regs next (by simp),regs canonical.modBase (by simp)]; exact sep next (by simp))
    (by rw [regs canonical.exp (by simp)]; exact h.exponent)
  have ei : ξ.vars index=ρ.vars index:=hfr.1 _ (by decide)
  have heinc : (Expr.add (.var index) (.lit 1)).evalB B ξ=some (ρ.vars index+1) := by
    have hn:=h.words count (by simp)
    have hx:=evalB_bin (op:=Bop.add)
      (evalB_var (by rw [ei]; exact wi) : (Expr.var index).evalB B ξ=some (ξ.vars index))
      (evalB_lit (by omega) : (Expr.lit 1).evalB B ξ=some 1)
      (by change ξ.vars index+1<B; rw [ei]; omega)
    simpa only [ei,Bop.apply] using hx
  let τ:=ξ.setVar index (ρ.vars index+1)
  have hτ : ValidMemory F B τ:=validMemory_setVar F hξ index _ (by decide) (by decide) (by decide)
  have hframe : Frame σ τ:=frame_trans hρ.frame
    (frame_trans (frame_of_call hfr) (frame_setIndex ξ _))
  refine ⟨τ,?_,⟨hτ,hframe,?_,?_,?_⟩,?_⟩
  · apply (hr.seq (Run.assign heinc)).mono
    simp only [Expr.size,addressExpr]
    omega
  · intro j hj ho
    have hmξ := hm j (by rw [hρ.frame.2.2.1]; exact hj)
      (by rw [regs acc (by simp)]; exact ho acc (by simp))
      (by rw [regs prod (by simp)]; exact ho prod (by simp))
      (by rw [regs next (by simp)]; exact ho next (by simp))
    exact hmξ.trans (hρ.memory j hj ho)
  · change ρ.vars index+1≤σ.vars count
    omega
  · have hA:=memoryFrame_read F hρ.memory _ (h.leftFits _ hi) (h.leftSeparate _ hi)
    have hB:=memoryFrame_read F hρ.memory _ (h.rightFits _ hi) (h.rightSeparate _ hi)
    rw [regs acc (by simp),hA,hB,hρ.value] at hv
    change decode F (slice F ξ canonical (σ.vars acc))=_
    rw [show τ.vars index=ρ.vars index+1 by simp [τ],hv,Finset.sum_range_succ]
    simp only [term]
    ring
  · simp [τ]

/-- Actual bounded execution of the entire strided dot loop, at all lengths
including zero. The initial accumulator is retained additively. -/
theorem loop_run {B : Nat} {σ : Env} (h : Input F B σ) (hz : σ.vars index=0) :
    ∃τ,Run B (.while (.lt (.var index) (.var count)) body) σ τ
        ((38+10000*(F.e+1)^2+2000*(F.e+1))*σ.vars count+4) ∧
      ValidMemory F B τ ∧ Frame σ τ ∧ MemoryFrame F σ τ ∧
      decode F (slice F τ canonical (σ.vars acc))=
        decode F (slice F σ canonical (σ.vars acc))+∑i∈Finset.range (σ.vars count),term F σ i := by
  let I:=Invariant F B σ
  let V:=fun τ:Env=>σ.vars count-τ.vars index
  have hdef : ∀τ,I τ → ∃v,(Cond.lt (.var index) (.var count)).evalB B τ=some v := by
    intro τ ht
    have ec:=frame_register ht.frame count (by simp)
    exact evalB_condLt_vars (ht.progress.trans_lt (h.words count (by simp)))
      (by rw [ec]; exact h.words count (by simp))
  have step : ∀ρ,I ρ → (Cond.lt (.var index) (.var count)).evalB B ρ=some true →
      ∃τ,Run B body ρ τ (34+10000*(F.e+1)^2+2000*(F.e+1)) ∧ I τ ∧ V τ<V ρ := by
    intro ρ ht hh
    have ec:=frame_register ht.frame count (by simp)
    have htest:=evalB_condLt
      (evalB_var (ht.progress.trans_lt (h.words count (by simp))) :
        (Expr.var index).evalB B ρ=some (ρ.vars index))
      (evalB_var (by rw [ec]; exact h.words count (by simp)) :
        (Expr.var count).evalB B ρ=some (ρ.vars count))
    rw [hh,ec] at htest
    have hi : ρ.vars index<σ.vars count:=by simpa using htest.symm
    obtain ⟨τ,hr,hτ,he⟩:=body_run F h ht hi
    refine ⟨τ,hr,hτ,?_⟩
    dsimp [V]
    rw [he]
    omega
  have hstart : I σ:=⟨h.valid,frame_refl σ,fun _ _ _=>rfl,by rw [hz]; omega,by simp [hz]⟩
  obtain ⟨τ,hr,ht,hfalse⟩:=Run.while_count I V _ hdef step hstart
  have ec:=frame_register ht.frame count (by simp)
  have htest:=evalB_condLt
    (evalB_var (ht.progress.trans_lt (h.words count (by simp))) :
      (Expr.var index).evalB B τ=some (τ.vars index))
    (evalB_var (by rw [ec]; exact h.words count (by simp)) :
      (Expr.var count).evalB B τ=some (τ.vars count))
  rw [hfalse,ec] at htest
  have hnot : ¬τ.vars index<σ.vars count:=by simpa using htest.symm
  have hn : τ.vars index=σ.vars count:=by have hh:=ht.progress; omega
  refine ⟨τ,?_,ht.valid,ht.frame,ht.memory,?_⟩
  · convert hr using 1 <;>
      simp only [V,hz,Nat.sub_zero,Cond.size,Expr.size] <;> ring
  · simpa only [hn] using ht.value

theorem Input.preserved {B : Nat} {σ τ : Env} (h : Input F B σ)
    (hv : ValidMemory F B τ) (hf : Frame σ τ) : Input F B τ := by
  have regs:=frame_register hf
  have ea (i:Nat) : address F τ baseA strideA i=address F σ baseA strideA i := by
    simp only [address,regs baseA (by simp),regs strideA (by simp)]
  have eb (i:Nat) : address F τ baseB strideB i=address F σ baseB strideB i := by
    simp only [address,regs baseB (by simp),regs strideB (by simp)]
  refine ⟨hv,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [regs x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)]
    exact h.words x hx
  · rw [regs canonical.exp (by simp)]; exact h.exponent
  · intro x hx
    unfold Fits
    rw [regs x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto),hf.2.2.1]
    exact h.buffers x hx
  · rw [regs acc (by simp),regs prod (by simp),regs next (by simp)]
    exact h.separated
  · intro x hx
    rw [regs x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto),regs canonical.modBase (by simp)]
    exact h.modulus x hx
  · intro i hi
    rw [regs count (by simp)] at hi
    unfold Fits
    rw [ea,hf.2.2.1]
    exact h.leftFits i hi
  · intro i hi
    rw [regs count (by simp)] at hi
    unfold Fits
    rw [eb,hf.2.2.1]
    exact h.rightFits i hi
  · intro i hi x hx
    rw [regs count (by simp)] at hi
    rw [regs x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto),ea]
    exact h.leftSeparate i hi x hx
  · intro i hi x hx
    rw [regs count (by simp)] at hi
    rw [regs x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto),eb]
    exact h.rightSeparate i hi x hx

theorem memoryFrame_trans {σ τ ξ : Env} (hf : Frame σ τ)
    (hm : MemoryFrame F σ τ) (hn : MemoryFrame F τ ξ) : MemoryFrame F σ ξ := by
  intro j hj ho
  apply (hn j (by rw [hf.2.2.1]; exact hj) ?_).trans (hm j hj ho)
  intro x hx
  rw [frame_register hf x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)]
  exact ho x hx

theorem term_preserved {B : Nat} {σ τ : Env} (h : Input F B σ)
    (hf : Frame σ τ) (hm : MemoryFrame F σ τ) {i : Nat} (hi : i<σ.vars count) :
    term F τ i=term F σ i := by
  have ea : address F τ baseA strideA i=address F σ baseA strideA i := by
    simp only [address,frame_register hf baseA (by simp),frame_register hf strideA (by simp)]
  have eb : address F τ baseB strideB i=address F σ baseB strideB i := by
    simp only [address,frame_register hf baseB (by simp),frame_register hf strideB (by simp)]
  simp only [term,ea,eb,memoryFrame_read F hm _ (h.leftFits i hi) (h.leftSeparate i hi),
    memoryFrame_read F hm _ (h.rightFits i hi) (h.rightSeparate i hi)]

/-- Initialization retains the cell frame needed by the full loop. -/
theorem zero_run {B : Nat} {σ : Env} (h : Input F B σ) :
    ∃τ,Run B (zeroCode acc) σ τ (6+1000*(F.e+1)) ∧
      ValidMemory F B τ ∧ CallPreserves σ τ ∧ MemoryFrame F σ τ ∧
      decode F (slice F τ canonical (σ.vars acc))=0 := by
  have wm : σ.vars canonical.modBase<B:=lt_of_le_of_lt (Nat.le_add_right _ _)
    (h.valid.modulus_fit.trans_lt h.valid.memory_word)
  have wc : σ.vars acc<B:=lt_of_le_of_lt (Nat.le_add_right _ _)
    ((h.buffers acc (by simp)).trans_lt h.valid.memory_word)
  have hea : (Expr.var canonical.modBase).evalB B σ=some (σ.vars canonical.modBase):=evalB_var wm
  have heb : (Expr.var canonical.modBase).evalB B
      (σ.setVar canonical.aBase (σ.vars canonical.modBase))=some (σ.vars canonical.modBase) := by
    simpa [Expr.evalB,canonical] using hea
  have heo : (Expr.var acc).evalB B
      ((σ.setVar canonical.aBase (σ.vars canonical.modBase)).setVar canonical.bBase (σ.vars canonical.modBase))=
      some (σ.vars acc) := by
    simpa [Expr.evalB,acc,canonical] using
      (evalB_var wc : (Expr.var acc).evalB B σ=some (σ.vars acc))
  obtain ⟨τ,hr,hτ,hv,hm,hf⟩:=dynamic_call_run F (.point .sub)
    (.var canonical.modBase) (.var canonical.modBase) (.var acc) h.valid hea heb heo
    h.valid.modulus_fit h.valid.modulus_fit (h.buffers acc (by simp))
    (h.modulus acc (by simp)) (h.modulus acc (by simp)) (h.modulus acc (by simp)) h.exponent
  refine ⟨τ,?_,hτ,hf,?_,?_⟩
  · simpa only [zeroCode,Expr.size,Primitive.cost] using hr
  · intro j hj ho
    exact hm j hj (ho acc (by simp))
  · simpa [Primitive.value,fieldValue] using hv

/-- The literal strided dot routine returns the actual dot product, preserves
all input cells, and has a fixed polynomial cost including initialization. -/
theorem routine_run {B : Nat} {σ : Env} (h : Input F B σ) :
    ∃τ,Run B routine σ τ
        ((38+10000*(F.e+1)^2+2000*(F.e+1))*σ.vars count+1000*(F.e+1)+12) ∧
      ValidMemory F B τ ∧ Frame σ τ ∧ MemoryFrame F σ τ ∧
      decode F (slice F τ canonical (σ.vars acc))=
        ∑i∈Finset.range (σ.vars count),term F σ i := by
  obtain ⟨ξ,hr,hξ,hf,hm,hzero⟩:=zero_run F h
  let ρ:=ξ.setVar index 0
  have hρ : ValidMemory F B ρ:=validMemory_setVar F hξ index 0 (by decide) (by decide) (by decide)
  have hframe : Frame σ ρ:=frame_trans (frame_of_call hf) (frame_setIndex ξ 0)
  have hmem : MemoryFrame F σ ρ:=hm
  have hinput:=Input.preserved F h hρ hframe
  obtain ⟨τ,hl,ht,hft,hmt,hv⟩:=loop_run F hinput (by simp [ρ])
  have hn : ρ.vars count=σ.vars count:=frame_register hframe count (by simp)
  have ha : ρ.vars acc=σ.vars acc:=frame_register hframe acc (by simp)
  have hB : 0<B:=by have hw:=h.valid.memory_word; omega
  have hassign:=Run.assign (x:=index) (evalB_lit hB : (Expr.lit 0).evalB B ξ=some 0)
  refine ⟨τ,?_,ht,frame_trans hframe hft,memoryFrame_trans F hframe hmem hmt,?_⟩
  · apply (hr.seq (hassign.seq hl)).mono
    simp only [Expr.size,hn]
    omega
  · rw [ha,hn] at hv
    have h0 : decode F (slice F ρ canonical (σ.vars acc))=0:=hzero
    rw [h0,zero_add] at hv
    refine hv.trans (Finset.sum_congr rfl ?_)
    intro i hi
    exact term_preserved F h hframe hmem (Finset.mem_range.mp hi)
end Mathproof.Problem18IMPMatrixDot20261001
end

-- Module 766/1686: Mathproof.Meta.Problem18IMPMatrixProductLoop20261001
section
/-! Actual static row-major multiplication code. The pending operational
refinement composes the actual strided-dot implementation; no Run premise is
part of this program. Output and three work slices are caller allocated. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPMatrixProductLoop20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open scoped BigOperators
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001

def rows : String := "P18.rows"
def columns : String := "P18.cols"
def total : String := "P18.matrix.total"
def outputIndex : String := "P18.matrix.outputIndex"
def savedA : String := "P18.matrix.savedA"
def savedB : String := "P18.matrix.savedB"
def savedOut : String := "P18.matrix.savedOut"
def workBase : String := "P18.workBase"

def chain (cs : List Com) : Com := cs.foldr Com.seq Com.skip

def rowExpr : Expr := .div (.var outputIndex) (.var columns)
def columnExpr : Expr := .sub (.var outputIndex) (.mul rowExpr (.var columns))
def offset (base : String) (entry : Expr) : Expr :=
  .add (.var base) (.mul (.var canonical.e) entry)

def body : Com := chain [
  .assign Problem18IMPMatrixDot20261001.baseA
    (offset savedA (.mul rowExpr (.var Problem18IMPMatrixDot20261001.count))),
  .assign Problem18IMPMatrixDot20261001.baseB (offset savedB columnExpr),
  Problem18IMPMatrixDot20261001.routine,
  call canonical (.var Problem18IMPMatrixDot20261001.acc)
    (.var Problem18IMPMatrixDot20261001.acc) (offset savedOut (.var outputIndex))
    (Primitive.point .copy).code,
  .assign outputIndex (.add (.var outputIndex) (.lit 1))]

/-- One flat output loop. For zero rows or columns it does not enter the body;
for zero inner dimension the actual dot routine writes zero to every output cell. -/
def routine : Com := chain [
  .assign savedA (.var canonical.aBase),
  .assign savedB (.var canonical.bBase),
  .assign savedOut (.var canonical.outBase),
  .assign Problem18IMPMatrixDot20261001.acc (.var workBase),
  .assign Problem18IMPMatrixDot20261001.prod (offset workBase (.lit 1)),
  .assign Problem18IMPMatrixDot20261001.next (offset workBase (.lit 2)),
  .assign Problem18IMPMatrixDot20261001.strideA (.lit 1),
  .assign Problem18IMPMatrixDot20261001.strideB (.var columns),
  .assign total (.mul (.var rows) (.var columns)),
  .assign outputIndex (.lit 0),
  .while (.lt (.var outputIndex) (.var total)) body,
  .assign canonical.aBase (.var savedA),
  .assign canonical.bBase (.var savedB),
  .assign canonical.outBase (.var savedOut)]

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Literal target entry in the original memory, before any output is written. -/
def productEntry (σ : Env) (a b width inner t : Nat) : K :=
  ∑k∈Finset.range inner,
    decode F (slice F σ canonical (a+F.e*((t/width)*inner+k))) *
    decode F (slice F σ canonical (b+F.e*(k*width+t%width)))

/-- A uniform ceiling to be discharged by the actual flat-loop Run proof. -/
def cost (e m n p : Nat) : Nat :=
  m*p*((38+10000*(e+1)^2+2000*(e+1))*n+2000*(e+1)+110)+150

/-- The row and column selected by the actual flat output counter. -/
def leftAddress (σ : Env) (t : Nat) : Nat :=
  σ.vars savedA+F.e*((t/σ.vars columns)*σ.vars Problem18IMPMatrixDot20261001.count)

def rightAddress (σ : Env) (t : Nat) : Nat :=
  σ.vars savedB+F.e*(t%σ.vars columns)

def outputAddress (σ : Env) (t : Nat) : Nat := σ.vars savedOut+F.e*t

/-- Only address registers change; all field coefficients remain in their
original cells. The output counter is installed only in the semantic state. -/
def prepared (σ : Env) (t : Nat) : Env :=
  (((σ.setVar outputIndex t).setVar Problem18IMPMatrixDot20261001.baseA (leftAddress F σ t)).setVar Problem18IMPMatrixDot20261001.baseB
    (rightAddress F σ t))

-- Routine address normalizations are Astra-authored; no Jev closure claimed.
theorem left_address_normalize (a e r n i : Nat) :
    a+e*(r*n)+e*(i*1)=a+e*(r*n+i) := by
  ring

theorem right_address_normalize (b e c i p : Nat) :
    b+e*c+e*(i*p)=b+e*(i*p+c) := by
  ring

theorem prepared_count (σ : Env) (t : Nat) :
    (prepared F σ t).vars Problem18IMPMatrixDot20261001.count=σ.vars Problem18IMPMatrixDot20261001.count := by
  simp [prepared,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,outputIndex]

theorem prepared_acc (σ : Env) (t : Nat) :
    (prepared F σ t).vars Problem18IMPMatrixDot20261001.acc=σ.vars Problem18IMPMatrixDot20261001.acc := by
  simp [prepared,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,outputIndex]

theorem prepared_term (σ : Env) (t i : Nat)
    (hsA : σ.vars Problem18IMPMatrixDot20261001.strideA=1) (hsB : σ.vars Problem18IMPMatrixDot20261001.strideB=σ.vars columns) :
    Problem18IMPMatrixDot20261001.term F (prepared F σ t) i=
      decode F (slice F σ canonical
        (σ.vars savedA+F.e*((t/σ.vars columns)*σ.vars Problem18IMPMatrixDot20261001.count+i))) *
      decode F (slice F σ canonical
        (σ.vars savedB+F.e*(i*σ.vars columns+t%σ.vars columns))) := by
  have ea : Problem18IMPMatrixDot20261001.address F (prepared F σ t) Problem18IMPMatrixDot20261001.baseA Problem18IMPMatrixDot20261001.strideA i=
      σ.vars savedA+F.e*((t/σ.vars columns)*σ.vars Problem18IMPMatrixDot20261001.count+i) := by
    have hb : (prepared F σ t).vars Problem18IMPMatrixDot20261001.baseA=leftAddress F σ t := by
      simp [prepared,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB]
    have hs : (prepared F σ t).vars Problem18IMPMatrixDot20261001.strideA=σ.vars Problem18IMPMatrixDot20261001.strideA := by
      simp [prepared,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,outputIndex]
    rw [Problem18IMPMatrixDot20261001.address,hb,hs,hsA]
    exact left_address_normalize _ _ _ _ _
  have eb : Problem18IMPMatrixDot20261001.address F (prepared F σ t) Problem18IMPMatrixDot20261001.baseB Problem18IMPMatrixDot20261001.strideB i=
      σ.vars savedB+F.e*(i*σ.vars columns+t%σ.vars columns) := by
    have hb : (prepared F σ t).vars Problem18IMPMatrixDot20261001.baseB=rightAddress F σ t := by
      simp [prepared]
    have hs : (prepared F σ t).vars Problem18IMPMatrixDot20261001.strideB=σ.vars Problem18IMPMatrixDot20261001.strideB := by
      simp [prepared,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,outputIndex]
    rw [Problem18IMPMatrixDot20261001.address,hb,hs,hsB]
    exact right_address_normalize _ _ _ _ _
  simp only [Problem18IMPMatrixDot20261001.term,ea,eb]
  rfl

/-- One actual matrix entry is computed by the static strided dot program.
The assumptions are explicit bounded-memory layout checks, not a supplied run. -/
theorem entry_dot_run {B : Nat} {σ : Env} (t : Nat)
    (hsA : σ.vars Problem18IMPMatrixDot20261001.strideA=1) (hsB : σ.vars Problem18IMPMatrixDot20261001.strideB=σ.vars columns)
    (h : Problem18IMPMatrixDot20261001.Input F B (prepared F σ t)) :
    ∃τ,Run B Problem18IMPMatrixDot20261001.routine (prepared F σ t) τ
      ((38+10000*(F.e+1)^2+2000*(F.e+1))*σ.vars Problem18IMPMatrixDot20261001.count+1000*(F.e+1)+12) ∧
      ValidMemory F B τ ∧ Problem18IMPMatrixDot20261001.Frame (prepared F σ t) τ ∧
      Problem18IMPMatrixDot20261001.MemoryFrame F (prepared F σ t) τ ∧
      decode F (slice F τ canonical (σ.vars Problem18IMPMatrixDot20261001.acc))=
        productEntry F σ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars Problem18IMPMatrixDot20261001.count) t := by
  obtain ⟨τ,hr,hτ,hf,hm,hv⟩:=Problem18IMPMatrixDot20261001.routine_run F h
  refine ⟨τ,?_,hτ,hf,hm,?_⟩
  · simpa only [prepared_count] using hr
  · rw [prepared_acc,prepared_count] at hv
    exact hv.trans (Finset.sum_congr rfl (fun i _=>prepared_term F σ t i hsA hsB))

end Mathproof.Problem18IMPMatrixProductLoop20261001
end

-- Module 767/1686: Mathproof.Meta.Problem18IMPMatrixProductStep20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPMatrixProductStep20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem setVar_current (σ : Env) (x : String) : σ.setVar x (σ.vars x)=σ := by
  rcases σ with ⟨v,a,i,o⟩
  have h : (fun y=>if y=x then v x else v y)=v := by
    funext y
    split_ifs with he
    · subst y; rfl
    · rfl
  change Env.mk _ a i o=Env.mk v a i o
  rw [h]

/-- Reassociation changes neither the executed steps nor the syntax of commands. -/
theorem run_seq_assoc {B cost : Nat} {a b c : Com} {σ τ : Env}
    (h : Run B (.seq (.seq a b) c) σ τ cost) :
    Run B (.seq a (.seq b c)) σ τ cost := by
  obtain ⟨t,ht,hb⟩:=h
  cases hb with
  | seq hab hc =>
    cases hab with
    | seq ha hb =>
      refine ⟨_,?_,.seq ha (.seq hb hc)⟩
      omega

def prepCode : Com := .seq
  (.assign baseA (offset savedA (.mul rowExpr (.var count))))
  (.assign baseB (offset savedB columnExpr))

structure Input (B : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  strideA_value : σ.vars strideA=1
  strideB_value : σ.vars strideB=σ.vars columns
  cols_word : σ.vars columns<B
  next_word : σ.vars outputIndex+1<B
  dot : Problem18IMPMatrixDot20261001.Input F B (prepared F σ (σ.vars outputIndex))
  output_fit : Fits F σ (outputAddress F σ (σ.vars outputIndex))
  output_work : ∀x∈[acc,prod,next],Disjoint F (outputAddress F σ (σ.vars outputIndex)) (σ.vars x)
  output_modulus : Disjoint F (outputAddress F σ (σ.vars outputIndex)) (σ.vars canonical.modBase)

theorem prepared_reg (σ : Env) (x : String)
    (ha:x≠baseA) (hb:x≠baseB) :
    (prepared F σ (σ.vars outputIndex)).vars x=σ.vars x := by
  rw [prepared,setVar_current]
  simp [Env.setVar,ha,hb]

theorem prepCode_run {B : Nat} {σ : Env} (h : Input F B σ) :
    Run B prepCode σ (prepared F σ (σ.vars outputIndex)) 22 := by
  let t:=σ.vars outputIndex
  have ht:t<B:=by dsimp [t]; have hh:=h.next_word; omega
  have hn : σ.vars count<B := by
    have hh:=h.dot.words count (by simp)
    simpa only [prepared_count] using hh
  have he : σ.vars canonical.e<B:=by rw [h.valid.degree]; exact h.valid.degree_word
  have hd:t/σ.vars columns<B:=(Nat.div_le_self _ _).trans_lt ht
  have er : rowExpr.evalB B σ=some (t/σ.vars columns) := by
    simpa only [rowExpr,Bop.apply] using evalB_bin (op:=Bop.div)
      (evalB_var ht) (evalB_var h.cols_word) hd
  have hleft : leftAddress F σ t<B := by
    have hh:=h.dot.words baseA (by simp)
    simpa [prepared,baseA,baseB] using hh
  have hright : rightAddress F σ t<B := by
    have hh:=h.dot.words baseB (by simp)
    simpa [prepared] using hh
  have hsa:σ.vars savedA<B:=by unfold leftAddress at hleft; omega
  have hsb:σ.vars savedB<B:=by unfold rightAddress at hright; omega
  have hmul:(t/σ.vars columns)*σ.vars count<B := by
    have hh:=F.degree_pos
    unfold leftAddress at hleft
    nlinarith
  have em:=evalB_bin (op:=Bop.mul) er (evalB_var hn) (by exact hmul)
  have em':(Expr.mul (.var canonical.e) (.mul rowExpr (.var count))).evalB B σ=
      some (F.e*((t/σ.vars columns)*σ.vars count)) := by
    simpa only [h.valid.degree,Bop.apply] using evalB_bin (op:=Bop.mul) (evalB_var he) em
      (by change σ.vars canonical.e*((t/σ.vars columns)*σ.vars count)<B
          rw [h.valid.degree]; unfold leftAddress at hleft; omega)
  have eA:(offset savedA (.mul rowExpr (.var count))).evalB B σ=some (leftAddress F σ t) := by
    simpa only [offset,leftAddress,Bop.apply] using evalB_bin (op:=Bop.add)
      (evalB_var hsa) em' hleft
  have hmod:=Nat.mod_add_div t (σ.vars columns)
  rw [Nat.mul_comm (σ.vars columns) (t/σ.vars columns)] at hmod
  have hquot:(t/σ.vars columns)*σ.vars columns<B:=by omega
  have eqp:=evalB_bin (op:=Bop.mul) er (evalB_var h.cols_word) hquot
  have ec:columnExpr.evalB B σ=some (t%σ.vars columns) := by
    have eh:=evalB_bin (op:=Bop.sub) (evalB_var ht) eqp
      (by change t-(t/σ.vars columns)*σ.vars columns<B; omega)
    have ee:t-(t/σ.vars columns)*σ.vars columns=t%σ.vars columns:=by omega
    change columnExpr.evalB B σ=some (t%σ.vars columns)
    change (Expr.sub (.var outputIndex) (.mul rowExpr (.var columns))).evalB B σ = some (t-(t/σ.vars columns)*σ.vars columns) at eh
    rw [ee] at eh
    exact eh
  have emod:=evalB_bin (op:=Bop.mul) (evalB_var he) ec
    (by change σ.vars canonical.e*(t%σ.vars columns)<B
        rw [h.valid.degree]; unfold rightAddress at hright; omega)
  have eB:(offset savedB columnExpr).evalB B σ=some (rightAddress F σ t) := by
    simpa only [offset,rightAddress,h.valid.degree,Bop.apply] using
      evalB_bin (op:=Bop.add) (evalB_var hsb) emod
        (by change σ.vars savedB+σ.vars canonical.e*(t%σ.vars columns)<B
            rw [h.valid.degree]; exact hright)
  have eB':(offset savedB columnExpr).evalB B (σ.setVar baseA (leftAddress F σ t))=
      some (rightAddress F σ t) := by
    simpa [offset,columnExpr,rowExpr,Expr.evalB,baseA,savedB,outputIndex,columns,canonical] using eB
  have hr:=(Run.assign (x:=baseA) eA).seq (Run.assign (x:=baseB) eB')
  rw [prepared,setVar_current]
  exact hr.mono (by simp [Expr.size,offset,rowExpr,columnExpr])

/-- The actual matrix-entry body includes address construction, dot product,
writeback, and increment; every memory cell outside the four output/work slices
is preserved. No Gaussian or field implementation is supplied as a premise. -/
theorem body_run {B : Nat} {σ : Env} (h : Input F B σ) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.body σ τ
      ((38+10000*(F.e+1)^2+2000*(F.e+1))*σ.vars count+2000*(F.e+1)+100) ∧
      ValidMemory F B τ ∧ τ.vars outputIndex=σ.vars outputIndex+1 ∧
      decode F (slice F τ canonical (outputAddress F σ (σ.vars outputIndex)))=
        productEntry F σ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars count) (σ.vars outputIndex) ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<outputAddress F σ (σ.vars outputIndex) ∨ outputAddress F σ (σ.vars outputIndex)+F.e≤j)→
        (∀x∈[acc,prod,next],j<σ.vars x ∨ σ.vars x+F.e≤j)→
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) := by
  let π:=prepared F σ (σ.vars outputIndex)
  obtain ⟨ξ,hd,hξ,hf,hm,hv⟩:=entry_dot_run F (σ.vars outputIndex) h.strideA_value h.strideB_value h.dot
  have regs (x:String) (hi:x≠index) (hc:x∉callRegisters) (ha:x≠baseA) (hb:x≠baseB) :
      ξ.vars x=σ.vars x := (hf.1 x hi hc).trans (prepared_reg F σ x ha hb)
  have eacc:ξ.vars acc=σ.vars acc:=regs _ (by decide) (by decide) (by decide) (by decide)
  have eout:ξ.vars savedOut=σ.vars savedOut:=regs _ (by decide) (by decide) (by decide) (by decide)
  have ei:ξ.vars outputIndex=σ.vars outputIndex:=regs _ (by decide) (by decide) (by decide) (by decide)
  have ee:ξ.vars canonical.e=F.e:=hξ.degree
  have em:ξ.vars canonical.modBase=σ.vars canonical.modBase:=regs _ (by decide) (by decide) (by decide) (by decide)
  have eq:ξ.vars canonical.exp=σ.vars canonical.exp:=regs _ (by decide) (by decide) (by decide) (by decide)
  have wa:ξ.vars acc<B := by
    rw [eacc]
    have hh:=h.dot.buffers acc (by simp)
    rw [prepared_acc] at hh
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (hh.trans_lt h.valid.memory_word)
  have wo:outputAddress F σ (σ.vars outputIndex)<B:=
    lt_of_le_of_lt (Nat.le_add_right _ _) (h.output_fit.trans_lt h.valid.memory_word)
  have ea:(Expr.var acc).evalB B ξ=some (σ.vars acc):=by
    simpa only [eacc] using (evalB_var wa : (Expr.var acc).evalB B ξ=some (ξ.vars acc))
  have eb:(Expr.var acc).evalB B (ξ.setVar canonical.aBase (σ.vars acc))=some (σ.vars acc):=by
    simpa [Expr.evalB,acc,canonical] using ea
  have wout:ξ.vars savedOut<B:=by unfold outputAddress at wo; rw [eout]; omega
  have wi:ξ.vars outputIndex<B:=by rw [ei]; have hh:=h.next_word; omega
  have wmul:ξ.vars canonical.e*ξ.vars outputIndex<B:=by
    rw [ee,ei]; unfold outputAddress at wo; omega
  have eo0:(offset savedOut (.var outputIndex)).evalB B ξ=
      some (outputAddress F σ (σ.vars outputIndex)) := by
    have ex:=evalB_bin (op:=Bop.mul) (evalB_var (by rw [ee]; exact hξ.degree_word)) (evalB_var wi) wmul
    simpa only [offset,outputAddress,ee,ei,eout,Bop.apply] using
      evalB_bin (op:=Bop.add) (evalB_var wout) ex
        (by change ξ.vars savedOut+ξ.vars canonical.e*ξ.vars outputIndex<B
            rw [eout,ee,ei]; exact wo)
  have eo:(offset savedOut (.var outputIndex)).evalB B
      ((ξ.setVar canonical.aBase (σ.vars acc)).setVar canonical.bBase (σ.vars acc))=
        some (outputAddress F σ (σ.vars outputIndex)) := by
    simpa [offset,Expr.evalB,savedOut,outputIndex,canonical] using eo0
  have ha: Fits F ξ (σ.vars acc):=by
    unfold Fits
    rw [hf.2.2.1]
    have hh:=h.dot.buffers acc (by simp)
    simpa only [prepared_acc] using hh
  have ho: Fits F ξ (outputAddress F σ (σ.vars outputIndex)):=by
    unfold Fits
    rw [hf.2.2.1]
    exact h.output_fit
  have hq:ξ.vars canonical.exp<B := by
    rw [eq]
    have hh:=h.dot.exponent
    simpa only [prepared_reg F σ canonical.exp (by decide) (by decide)] using hh
  obtain ⟨ζ,hcopy,hζ,hvalue,hcells,hframe⟩:=dynamic_call_run F (.point .copy)
    (.var acc) (.var acc) (offset savedOut (.var outputIndex)) hξ ea eb eo ha ha ho
    (h.output_work acc (by simp)) (h.output_work acc (by simp))
    (by rw [em]; exact h.output_modulus) hq
  have ezi:ζ.vars outputIndex=σ.vars outputIndex:=
    (hframe.1 _ (by decide)).trans ei
  have einc:(Expr.add (.var outputIndex) (.lit 1)).evalB B ζ=some (σ.vars outputIndex+1):=by
    have hx:=evalB_bin (op:=Bop.add)
      (evalB_var (by rw [ezi]; have hh:=h.next_word; omega) :
        (Expr.var outputIndex).evalB B ζ=some (ζ.vars outputIndex))
      (evalB_lit (by have hh:=h.next_word; omega) : (Expr.lit 1).evalB B ζ=some 1)
      (by change ζ.vars outputIndex+1<B; rw [ezi]; exact h.next_word)
    simpa only [ezi,Bop.apply] using hx
  let τ:=ζ.setVar outputIndex (σ.vars outputIndex+1)
  have ht:ValidMemory F B τ:=validMemory_setVar F hζ outputIndex _ (by decide) (by decide) (by decide)
  refine ⟨τ,?_,ht,by simp [τ],?_,?_⟩
  · have htail:=(Run.assign (x:=outputIndex) einc).seq (Run.skip (B:=B))
    have hr:=(prepCode_run F h).seq (hd.seq (hcopy.seq htail))
    apply (run_seq_assoc hr).mono
    simp only [Expr.size,Primitive.cost,offset]
    omega
  · have hh : decode F (slice F ζ canonical (outputAddress F σ (σ.vars outputIndex)))=
        decode F (slice F ξ canonical (σ.vars acc)) := by
      simpa only [Primitive.value, fieldValue] using hvalue
    exact hh.trans hv
  · intro j hj hout hwork
    have hjξ:j<(ξ.arrs canonical.mem).length:=by rw [hf.2.2.1]; exact hj
    apply (hcells j hjξ hout).trans
    apply hm j hj
    intro x hx
    rw [prepared_reg F σ x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl <;> decide)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl <;> decide)]
    exact hwork x hx

end Mathproof.Problem18IMPMatrixProductStep20261001
end

-- Module 768/1686: Mathproof.Meta.Problem18IMPMatrixProductExecution20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPMatrixProductExecution20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductStep20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

def clobbers : List String := callRegisters++[baseA,baseB,index,outputIndex]
def protectedRegisters : List String :=
  [count,columns,total,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,
   canonical.modBase,canonical.exp]
def Frame (σ τ : Env) : Prop :=
  (∀x,x∉clobbers → τ.vars x=σ.vars x) ∧
  (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
  (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

theorem protected_not_clobbered : ∀x∈protectedRegisters,x∉clobbers := by decide

theorem frame_register {σ τ : Env} (hf : Frame σ τ) (x : String)
    (hx : x∈protectedRegisters) : τ.vars x=σ.vars x :=
  hf.1 x (protected_not_clobbered x hx)

theorem body_writes : scalarWrites Problem18IMPMatrixProductLoop20261001.body ⊆ clobbers.toFinset := by decide

theorem body_arrays : arrayWrites Problem18IMPMatrixProductLoop20261001.body ⊆
    {canonical.mem,canonical.scratch} := by decide

theorem body_frame {B c : Nat} {σ τ : Env}
    (h : Run B Problem18IMPMatrixProductLoop20261001.body σ τ c) : Frame σ τ := by
  have hf:=run_frame h
  refine ⟨?_,?_,hf.2.2.1,hf.2.2.2.1 (by repeat constructor),hf.2.2.2.2 (by repeat constructor)⟩
  · intro x hx
    exact hf.1 x (fun he=>hx (List.mem_toFinset.mp (body_writes he)))
  · intro a hm hs
    apply hf.2.1 a
    intro he
    have hh:=body_arrays he
    simpa only [Finset.mem_insert,Finset.mem_singleton,hm,hs,or_self] using hh

theorem frame_refl (σ : Env) : Frame σ σ :=
  ⟨fun _ _=>rfl,fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩

theorem frame_trans {σ τ ξ : Env} (h : Frame σ τ) (g : Frame τ ξ) : Frame σ ξ :=
  ⟨fun x hx=>(g.1 x hx).trans (h.1 x hx),
   fun a hm hs=>(g.2.1 a hm hs).trans (h.2.1 a hm hs),
   fun a=>(g.2.2.1 a).trans (h.2.2.1 a),g.2.2.2.1.trans h.2.2.2.1,
   g.2.2.2.2.trans h.2.2.2.2⟩

theorem frame_setCounter (σ : Env) (t : Nat) : Frame σ (σ.setVar outputIndex t) := by
  refine ⟨?_,fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩
  intro x hx
  have he:x≠outputIndex:=by intro he; subst x; exact hx (by simp [clobbers])
  simp [Env.setVar,he]

/-- Transport of literal allocation and word checks through previous iterations;
no execution or arithmetic implementation occurs among these premises. -/
theorem input_transport {B : Nat} {σ τ : Env}
    (h : Problem18IMPMatrixProductStep20261001.Input F B σ)
    (hv : ValidMemory F B τ) (hf : Frame σ τ)
    (hi : τ.vars outputIndex=σ.vars outputIndex) :
    Problem18IMPMatrixProductStep20261001.Input F B τ := by
  have regs:=frame_register hf
  have ea : leftAddress F τ (τ.vars outputIndex)=leftAddress F σ (σ.vars outputIndex) := by
    simp only [leftAddress,hi,regs savedA (by simp [protectedRegisters]),
      regs columns (by simp [protectedRegisters]),regs count (by simp [protectedRegisters])]
  have eb : rightAddress F τ (τ.vars outputIndex)=rightAddress F σ (σ.vars outputIndex) := by
    simp only [rightAddress,hi,regs savedB (by simp [protectedRegisters]),
      regs columns (by simp [protectedRegisters])]
  have eo : outputAddress F τ (τ.vars outputIndex)=outputAddress F σ (σ.vars outputIndex) := by
    simp only [outputAddress,hi,regs savedOut (by simp [protectedRegisters])]
  have hpv : ValidMemory F B (prepared F τ (τ.vars outputIndex)) := by
    rw [prepared,setVar_current]
    exact validMemory_setVar F
      (validMemory_setVar F hv baseA _ (by decide) (by decide) (by decide))
      baseB _ (by decide) (by decide) (by decide)
  have hpf : Problem18IMPMatrixDot20261001.Frame
      (prepared F σ (σ.vars outputIndex)) (prepared F τ (τ.vars outputIndex)) := by
    refine ⟨?_,hf.2⟩
    intro x hx hc
    by_cases ha:x=baseA
    · subst x
      simpa [prepared,baseA,baseB] using ea
    by_cases hb:x=baseB
    · subst x
      simpa [prepared] using eb
    rw [prepared_reg F τ x ha hb,prepared_reg F σ x ha hb]
    by_cases ho:x=outputIndex
    · subst x; exact hi
    exact hf.1 x (by simpa only [clobbers,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,not_or] using And.intro hc ⟨ha,hb,hx,ho⟩)
  refine ⟨hv,?_,?_,?_,?_,Problem18IMPMatrixDot20261001.Input.preserved F h.dot hpv hpf,?_,?_,?_⟩
  · rw [regs strideA (by simp [protectedRegisters])]; exact h.strideA_value
  · rw [regs strideB (by simp [protectedRegisters]),regs columns (by simp [protectedRegisters])]
    exact h.strideB_value
  · rw [regs columns (by simp [protectedRegisters])]; exact h.cols_word
  · rw [hi]; exact h.next_word
  · unfold Fits
    rw [eo,hf.2.2.1]
    exact h.output_fit
  · intro x hx
    rw [eo,regs x (by simp only [protectedRegisters,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)]
    exact h.output_work x hx
  · rw [eo,regs canonical.modBase (by simp [protectedRegisters])]
    exact h.output_modulus

/-- Counter updates do not change any protected parameter. -/
theorem frame_leftCounter {σ τ : Env} (h : Frame σ τ) (t : Nat) :
    Frame (σ.setVar outputIndex t) τ := by
  refine ⟨?_,h.2⟩
  intro x hx
  have he:x≠outputIndex:=by intro he; subst x; exact hx (by simp [clobbers])
  simpa [Env.setVar,he] using h.1 x hx

/-- Caller allocation for the literal outer loop. Each clause is a numeric
slice/word check, and contains neither a Run nor an abstract macro supplier. -/
structure LoopInput (B : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  start : σ.vars outputIndex=0
  bound : σ.vars total<B
  layout : ∀t<σ.vars total,
    Problem18IMPMatrixProductStep20261001.Input F B (σ.setVar outputIndex t)
  readFits : ∀t<σ.vars total,∀k<σ.vars count,
    ∀a∈[σ.vars savedA+F.e*((t/σ.vars columns)*σ.vars count+k),
         σ.vars savedB+F.e*(k*σ.vars columns+t%σ.vars columns)],Fits F σ a
  readSeparated : ∀t<σ.vars total,∀k<σ.vars count,
    ∀a∈[σ.vars savedA+F.e*((t/σ.vars columns)*σ.vars count+k),
         σ.vars savedB+F.e*(k*σ.vars columns+t%σ.vars columns)],
      (a+F.e≤σ.vars savedOut ∨ σ.vars savedOut+F.e*σ.vars total≤a) ∧
      ∀x∈[acc,prod,next],Disjoint F (σ.vars x) a

def Outside (σ : Env) (j : Nat) : Prop :=
  (j<σ.vars savedOut ∨ σ.vars savedOut+F.e*σ.vars total≤j) ∧
  ∀x∈[acc,prod,next],j<σ.vars x ∨ σ.vars x+F.e≤j

def MemoryFrame (σ τ : Env) : Prop :=
  ∀j<(σ.arrs canonical.mem).length,Outside F σ j→
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0

structure Invariant (B : Nat) (σ τ : Env) : Prop where
  valid : ValidMemory F B τ
  frame : Frame σ τ
  memory : MemoryFrame F σ τ
  progress : τ.vars outputIndex≤σ.vars total
  values : ∀t<τ.vars outputIndex,
    decode F (slice F τ canonical (σ.vars savedOut+F.e*t))=
      productEntry F σ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars count) t

theorem read_preserved {B : Nat} {σ τ : Env} (h : LoopInput F B σ)
    (hm : MemoryFrame F σ τ) (t k a : Nat) (ht:t<σ.vars total) (hk:k<σ.vars count)
    (ha:a∈[σ.vars savedA+F.e*((t/σ.vars columns)*σ.vars count+k),
         σ.vars savedB+F.e*(k*σ.vars columns+t%σ.vars columns)]) :
    slice F τ canonical a=slice F σ canonical a := by
  funext i
  have hfit:=h.readFits t ht k hk a ha
  obtain ⟨ho,hw⟩:=h.readSeparated t ht k hk a ha
  apply hm
  · have hi:=i.isLt; unfold Fits at hfit; omega
  · constructor
    · have hi:=i.isLt; rcases ho with ho|ho <;> omega
    · intro x hx
      have hh:=hw x hx; have hi:=i.isLt
      rcases hh with hh|hh <;> omega

theorem productEntry_preserved {B : Nat} {σ τ : Env} (h : LoopInput F B σ)
    (hm : MemoryFrame F σ τ) (t : Nat) (ht:t<σ.vars total) :
    productEntry F τ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars count) t=
      productEntry F σ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars count) t := by
  unfold productEntry
  apply Finset.sum_congr rfl
  intro k hk
  have hkn:=Finset.mem_range.mp hk
  rw [read_preserved F h hm t k _ ht hkn (by simp),
      read_preserved F h hm t k _ ht hkn (by simp)]

end Mathproof.Problem18IMPMatrixProductExecution20261001
end

-- Module 788/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPConst20261001
section
/-!
# Loading a small constant into a slot

`constLoad q ci S v` writes the canonical coefficient vector `(v, 0, …, 0)` of the field element
`v` (for `v < p`) into slot `S` by direct stores, using the scalar `ci` as cell counter.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPConst20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

theorem getD_set (l : List ℕ) (i v j : ℕ) :
    (l.set i v).getD j 0 = if j = i ∧ i < l.length then v else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (Nat.le_of_not_lt h2)]
  · simp [h1, Ne.symm h1]

def constBody (r : FieldNames) (q : RNames) (ci : String) (S : Expr) : Com :=
  .seq (.store r.mem (plus (addr r q.WS S) (.var ci)) (.lit 0))
    (.assign ci (plus (.var ci) (.lit 1)))

/-- Write the constant `v` into slot `S`. -/
def constLoad (r : FieldNames) (q : RNames) (ci : String) (S : Expr) (v : ℕ) : Com :=
  .seq (.assign ci (.lit 0))
    (.seq (.while (.lt (.var ci) (.var r.e)) (constBody r q ci S))
      (.store r.mem (addr r q.WS S) (.lit v)))

def constCost (S : Expr) (e : ℕ) : ℕ := 2 + (4 + (S.size + 12)) * e + 4 + (S.size + 6)

theorem decode_const (v : ℕ) :
    decode F (fun i : Fin F.e => if i.val = 0 then v else 0) = (v : K) := by
  unfold decode
  rw [Finset.sum_eq_single ⟨0, F.degree_pos⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

theorem evalB_addr_reg {B : ℕ} {τ : Env} (q : RNames) {S : Expr} {W sv : ℕ}
    (hW : τ.vars q.WS = W) (he : τ.vars r.e = F.e) (hS : S.evalB B τ = some sv)
    (hlt : W + sv * F.e < B) (heB : F.e < B) :
    (addr r q.WS S).evalB B τ = some (W + sv * F.e) := by
  unfold addr
  have h1 : (Expr.var r.e).evalB B τ = some F.e := by rw [← he]; exact evalB_var (by rw [he]; exact heB)
  have h2 : (Expr.bin .mul S (.var r.e)).evalB B τ = some (sv * F.e) :=
    evalB_bin hS h1 (by change sv * F.e < B; omega)
  have h3 : (Expr.var q.WS).evalB B τ = some W := by rw [← hW]; exact evalB_var (by rw [hW]; omega)
  exact evalB_bin h3 h2 (by change W + sv * F.e < B; exact hlt)

/-- **Loading a constant.** -/
theorem const_run (q : RNames) (ci : String) (hciS : ci ∉ regNames r) (hciW : ci ≠ q.WS)
    (l : List String) (hl : ∀ x ∈ l, x ≠ ci) (S : Expr) (hSp : VarsIn l S)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {sv v : ℕ}
    (hSv : S.evalB B σ = some sv) (hsv : sv < Sn) (hv : v < F.p) :
    ∃ τ, Run B (constLoad r q ci S v) σ τ (constCost S F.e) ∧ Slots F r q.WS Sn B τ ∧
      val F r q.WS τ sv = (v : K) ∧ (∀ s < Sn, s ≠ sv → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ≠ ci → τ.vars x = σ.vars x) ∧ (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  classical
  have hb := hS.base
  have heB := e_lt F r hb
  have hSB := hS.slots_word
  have hlenB := hb.memory_word
  have hfit := hS.fit
  set W := σ.vars q.WS with hWdef
  set len := (σ.arrs r.mem).length with hlen
  set base := W + sv * F.e with hbase
  have hsv' : sv * F.e + F.e ≤ Sn * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsv); rw [Nat.succ_mul] at this; exact this
  have hbl : base + F.e ≤ len := by omega
  have hce : ci ≠ r.e := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hcp : ci ≠ r.p := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hcm : ci ≠ r.modBase := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hcx : ci ≠ r.exp := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hmS : r.mem ≠ r.scratch := hb.names.2
  let I : Env → Prop := fun τ =>
    τ.vars ci ≤ F.e ∧ (∀ x, x ≠ ci → τ.vars x = σ.vars x) ∧ (τ.arrs r.mem).length = len ∧
    (∀ j, (τ.arrs r.mem).getD j 0 =
      if base ≤ j ∧ j < base + τ.vars ci then 0 else (σ.arrs r.mem).getD j 0) ∧
    (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar ci 0) := by
    refine ⟨by simp, fun x hx => by simp [hx], by simp [len], fun j => by simp, fun a _ => rfl,
      rfl, rfl⟩
  have heτ : ∀ τ, I τ → τ.vars r.e = F.e := fun τ hτ => by
    rw [hτ.2.1 r.e (Ne.symm hce)]; exact hb.degree
  have hWτ : ∀ τ, I τ → τ.vars q.WS = W := fun τ hτ => hτ.2.1 q.WS (Ne.symm hciW)
  have hSτ : ∀ τ, I τ → S.evalB B τ = some sv := fun τ hτ => by
    rw [evalB_congr_varsIn (fun x hx => hτ.2.1 x (hl x hx)) S hSp]; exact hSv
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var ci) (.var r.e)).evalB B τ = some b := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.1; omega) (by rw [heτ τ hτ]; exact heB)
  have hstep : ∀ τ, I τ → (Cond.lt (.var ci) (.var r.e)).evalB B τ = some true →
      ∃ τ', Run B (constBody r q ci S) τ τ' (S.size + 12) ∧ I τ' ∧
        F.e - τ'.vars ci < F.e - τ.vars ci := by
    intro τ hτ hc
    have he' := heτ τ hτ
    obtain ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩ := hτ
    have hilt : τ.vars ci < F.e := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [he']; exact heB))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [he'] at hc; exact hc
    have hA := evalB_addr_reg (F := F) (r := r) q (hregs q.WS (Ne.symm hciW)) he'
      (hSτ τ ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩) (by omega) heB
    have hidx : (plus (addr r q.WS S) (.var ci)).evalB B τ = some (base + τ.vars ci) :=
      evalB_plus_var hA rfl (by omega)
    have hst := Run.store (a := r.mem) hidx (evalB_lit (σ := τ) (B := B) (by omega : 0 < B))
      (by rw [hlenτ]; omega)
    set τ1 := τ.setArr r.mem (base + τ.vars ci) 0 with hτ1
    have hinc : (plus (.var ci) (.lit 1)).evalB B τ1 = some (τ.vars ci + 1) := by
      unfold plus
      exact evalB_bin (evalB_var (σ := τ1) (by simp only [hτ1, vars_setArr]; omega))
        (evalB_lit (by omega)) (by change τ1.vars ci + 1 < B; simp only [hτ1, vars_setArr]; omega)
    refine ⟨τ1.setVar ci (τ.vars ci + 1), ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hst.seq (Run.assign hinc)).mono ?_
      have e1 : (plus (addr r q.WS S) (Expr.var ci)).size = S.size + 6 := by
        simp only [plus, addr, Expr.size]; omega
      have e2 : (plus (Expr.var ci) (Expr.lit 1)).size = 3 := rfl
      rw [e1, e2]; simp only [Expr.size]; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx
      simp only [vars_setVar, if_neg hx, hτ1, vars_setArr]
      exact hregs x hx
    · simp only [arrs_setVar, hτ1, arrs_setArr, if_true, List.length_set]; exact hlenτ
    · intro j
      simp only [arrs_setVar, hτ1, arrs_setArr, if_true, vars_setVar, eq_self_iff_true]
      rw [getD_set, hcells j]
      by_cases hj : j = base + τ.vars ci
      · simp [hj, hlenτ]; omega
      · have : ¬ (j = base + τ.vars ci ∧ base + τ.vars ci < (τ.arrs r.mem).length) :=
          fun h => hj h.1
        rw [if_neg this]
        by_cases hr : base ≤ j ∧ j < base + τ.vars ci
        · rw [if_pos hr, if_pos ⟨hr.1, by omega⟩]
        · rw [if_neg hr, if_neg (by omega)]
    · intro a ha
      simp only [arrs_setVar, hτ1, arrs_setArr, if_neg ha]; exact harr a ha
    · simp only [inp_setVar, hτ1, inp_setArr]; exact hinp
    · simp only [out_setVar, hτ1, out_setArr]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => F.e - τ.vars ci) (S.size + 12) hdef
    hstep hI0
  have he' := heτ τw hIw
  obtain ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩ := hIw
  have hceq : τw.vars ci = F.e := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [he']; exact heB))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [he'] at hcw; omega
  have hAw := evalB_addr_reg (F := F) (r := r) q (hregs q.WS (Ne.symm hciW)) he'
    (hSτ τw ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩) (by omega) heB
  have hfin := Run.store (a := r.mem) hAw (evalB_lit (σ := τw) (B := B) (n := v) (by
    have := Nat.le_of_lt_succ (Nat.lt_succ_of_lt hv); have := F.prime.two_le
    have := hb.arithmetic_word; nlinarith)) (by rw [hlenτ]; have := F.degree_pos; omega)
  set τf := τw.setArr r.mem base v with hτf
  have hcellsf : ∀ j, (τf.arrs r.mem).getD j 0 =
      if j = base then v else if base ≤ j ∧ j < base + F.e then 0 else (σ.arrs r.mem).getD j 0 := by
    intro j
    simp only [hτf, arrs_setArr, if_true]
    rw [getD_set, hcells j, hceq]
    by_cases hj : j = base
    · have := F.degree_pos; simp [hj, hlenτ]; omega
    · simp [hj]
  have hlenf : (τf.arrs r.mem).length = len := by
    simp only [hτf, arrs_setArr, if_true, List.length_set]; exact hlenτ
  have hregsf : ∀ x, x ≠ ci → τf.vars x = σ.vars x := fun x hx => by
    simp only [hτf, vars_setArr]; exact hregs x hx
  have harrf : ∀ a, a ≠ r.mem → τf.arrs a = σ.arrs a := fun a ha => by
    simp only [hτf, arrs_setArr, if_neg ha]; exact harr a ha
  have hWf : τf.vars q.WS = W := hregsf q.WS (Ne.symm hciW)
  -- slices
  have hslice_other : ∀ s < Sn, s ≠ sv →
      slice F τf r (W + s * F.e) = slice F σ r (W + s * F.e) := by
    intro s hs hne
    funext i
    simp only [slice]
    rw [hcellsf]
    have hi := i.isLt
    have hs' : s * F.e + F.e ≤ Sn * F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs); rw [Nat.succ_mul] at this; exact this
    rcases slot_disjoint hne W (e := F.e) with h | h
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  have hslice_sv : slice F τf r base = fun i => if i.val = 0 then v else 0 := by
    funext i
    simp only [slice]
    rw [hcellsf]
    by_cases hi : i.val = 0
    · simp [hi]
    · rw [if_neg (by omega), if_pos ⟨by omega, by have := i.isLt; omega⟩, if_neg hi]
  have hmodv : ∀ i : Fin F.e, (τf.arrs r.mem).getD (σ.vars r.modBase + i.val) 0 =
      (σ.arrs r.mem).getD (σ.vars r.modBase + i.val) 0 := by
    intro i
    rw [hcellsf]
    have hi := i.isLt
    rcases hS.modulus_apart with h | h
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨τf, ?_, ⟨⟨hb.names, ?_, ?_, hb.arithmetic_word, hb.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_, hb.priv⟩,
    hS.ws_reg, ?_, ?_, ?_, hSB⟩, ?_, ?_, hregsf, harrf, ?_, ?_⟩
  · refine ((Run.assign (x := ci) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq
      (hrw.seq hfin)).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (addr r q.WS S).size = S.size + 4 := addr_size r q.WS S
    have e2 : (Cond.lt (Expr.var ci) (Expr.var r.e)).size = 3 := rfl
    rw [e1, e2]; simp only [Expr.size]; unfold constCost; ring_nf; try omega
  · rw [hregsf r.e (Ne.symm hce)]; exact hb.degree
  · rw [hregsf r.p (Ne.symm hcp)]; exact hb.prime
  · rw [hlenf]; exact hlenB
  · rw [harrf r.scratch (Ne.symm hmS)]; exact hb.scratch_word
  · rw [harrf r.scratch (Ne.symm hmS)]; exact hb.scratch_fit
  · rw [hlenf, hregsf r.modBase (Ne.symm hcm)]; exact hb.modulus_fit
  · intro i; rw [hregsf r.modBase (Ne.symm hcm), hmodv]; exact hb.modulus_value i
  · rw [hregsf r.exp (Ne.symm hcx)]; exact hb.exp_word
  · rw [hWf, hlenf]; exact hfit
  · rw [hWf, hregsf r.modBase (Ne.symm hcm)]; exact hS.modulus_apart
  · intro s hs
    rw [hWf]
    by_cases hss : s = sv
    · rw [hss, hslice_sv]
      intro i
      by_cases hi : i.val = 0
      · simp only [hi, if_true]; exact hv
      · simp only [hi, if_false]; exact F.prime.pos
    · rw [hslice_other s hs hss]; exact hS.canon s hs
  · unfold val; rw [hWf, hslice_sv]; exact decode_const v
  · intro s hs hne; unfold val; rw [hWf, hslice_other s hs hne]
  · simp only [hτf, inp_setArr]; exact hinp
  · simp only [hτf, out_setArr]; exact hout

end Mathproof.Problem18ClaudeIMPConst20261001
end

-- Module 789/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPGather20261001
section
/-!
# Static gathers

`gatherCom M q src dst tbl i₀` is straight-line code: for the `t`-th entry of the static table
`tbl`, slot `dst + i₀ + t` receives a copy of slot `src + k` when the entry is `some k`, and of the
zero slot `0` when it is `none`.  Programs whose index maps are fixed by the format parameters
(Macaulay shifts, reindexings) are compiled to such gathers, so their refinement proofs need no
index arithmetic inside the program.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPGather20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- The source slot of a table entry. -/
def gsrc (src : Expr) : Option ℕ → Expr
  | some k => plus src (.lit k)
  | none => .lit 0

theorem gsrc_size_le (src : Expr) (o : Option ℕ) : (gsrc src o).size ≤ src.size + 2 := by
  cases o <;> simp [gsrc, plus, Expr.size]

/-- The gather. -/
def gatherCom (M : FieldMacros F r) (q : RNames) (src dst : Expr) :
    List (Option ℕ) → ℕ → Com
  | [], _ => .skip
  | o :: os, i => .seq (mcall r q M.copy (gsrc src o) (gsrc src o) (plus dst (.lit i)))
      (gatherCom M q src dst os (i + 1))

def gatherStep (M : FieldMacros F r) (src dst : Expr) : ℕ :=
  21 + 2 * src.size + dst.size + M.costPoint

def gatherCost (M : FieldMacros F r) (src dst : Expr) (L : ℕ) : ℕ :=
  L * gatherStep M src dst + 1

/-- The value a table entry selects. -/
def gval (g : ℕ → K) (sv : ℕ) : Option ℕ → K
  | some k => g (sv + k)
  | none => 0

/-- **The gather.** -/
theorem gather_run (M : FieldMacros F r) (q : RNames) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r) (src dst : Expr) (hsp : VarsIn l src) (hdp : VarsIn l dst)
    {B Sn : ℕ} {sv dv : ℕ} :
    ∀ (tbl : List (Option ℕ)) (i₀ : ℕ) (σ : Env), Slots F r q.WS Sn B σ →
      src.evalB B σ = some sv → dst.evalB B σ = some dv → val F r q.WS σ 0 = 0 →
      1 ≤ dv + i₀ → dv + i₀ + tbl.length ≤ Sn →
      (∀ k, some k ∈ tbl → sv + k < Sn ∧ (sv + k < dv + i₀ ∨ dv + i₀ + tbl.length ≤ sv + k)) →
      ∃ τ, Run B (gatherCom M q src dst tbl i₀) σ τ (gatherCost M src dst tbl.length) ∧
        Slots F r q.WS Sn B τ ∧
        (∀ t (ht : t < tbl.length),
          val F r q.WS τ (dv + i₀ + t) = gval (val F r q.WS σ) sv tbl[t]) ∧
        (∀ s < Sn, (s < dv + i₀ ∨ dv + i₀ + tbl.length ≤ s) →
          val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ∉ regNames r → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
        τ.out = σ.out := by
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => hl _ h (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => hl _ h (by simp [regNames, scalarNames])) e he
  intro tbl
  induction tbl with
  | nil =>
    intro i₀ σ hS _ _ _ _ _ _
    refine ⟨σ, Run.skip.mono (by simp [gatherCost]), hS, fun t ht => by simp at ht,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | cons o os ih =>
    intro i₀ σ hS hsv hdv hz h1 hfit hsrc
    have hSB := hS.slots_word
    simp only [List.length_cons] at hfit hsrc
    -- the source slot
    obtain ⟨sa, hsa, hsaS, hsane, hsav⟩ : ∃ sa, (gsrc src o).evalB B σ = some sa ∧ sa < Sn ∧
        sa ≠ dv + i₀ ∧ val F r q.WS σ sa = gval (val F r q.WS σ) sv o := by
      cases o with
      | none =>
        exact ⟨0, evalB_lit (by omega), by omega, by omega, by simp [gval, hz]⟩
      | some k =>
        have hk := hsrc k (by simp)
        refine ⟨sv + k, ?_, hk.1, by omega, rfl⟩
        unfold gsrc plus
        exact evalB_bin hsv (evalB_lit (by omega)) (by change sv + k < B; omega)
    have hNa : NoVar r.aBase (gsrc src o) := by
      cases o with
      | none => trivial
      | some k => exact ⟨hlA src hsp, trivial⟩
    have hdo : (plus dst (.lit i₀)).evalB B σ = some (dv + i₀) := by
      unfold plus; exact evalB_bin hdv (evalB_lit (by omega)) (by change dv + i₀ < B; omega)
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.copy_spec hS (gsrc src o) (gsrc src o)
      (plus dst (.lit i₀)) hsa hsa hdo hNa ⟨hlA dst hdp, trivial⟩ ⟨hlB dst hdp, trivial⟩
      hsaS hsaS (by omega) (Ne.symm hsane) (Ne.symm hsane)
    have hreg1 : ∀ x, x ∉ regNames r → τ1.vars x = σ.vars x := call_regs_all hc1
    have hsv1 : src.evalB B τ1 = some sv := by
      rw [evalB_congr_varsIn (fun x hx => hreg1 x (hl x hx)) src hsp]; exact hsv
    have hdv1 : dst.evalB B τ1 = some dv := by
      rw [evalB_congr_varsIn (fun x hx => hreg1 x (hl x hx)) dst hdp]; exact hdv
    have hz1 : val F r q.WS τ1 0 = 0 := by
      rw [call_val hc1 (by omega) (by omega)]; exact hz
    obtain ⟨τ, hr, hSτ, hvals, hfr, hregs, harr, hinp, hout⟩ := ih (i₀ + 1) τ1 hc1.slots hsv1
      hdv1 hz1 (by omega) (by omega) (fun k hk => by
        have := hsrc k (List.mem_cons_of_mem _ hk); omega)
    refine ⟨τ, ?_, hSτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hr1.seq hr).mono ?_
      have e1 := gsrc_size_le src o
      have e2 : (plus dst (Expr.lit i₀)).size = dst.size + 2 := rfl
      rw [e2]
      unfold gatherCost gatherStep
      simp only [List.length_cons]
      nlinarith
    · intro t ht
      cases t with
      | zero =>
        rw [hfr _ (by omega) (Or.inl (by omega)), Nat.add_zero, hv1]
        simp only [List.getElem_cons_zero]
        rw [← hsav]
      | succ t =>
        have := hvals t (by simpa using ht)
        rw [show dv + i₀ + (t + 1) = dv + (i₀ + 1) + t by omega, this]
        simp only [List.getElem_cons_succ]
        cases hot : os[t]'(by simpa using ht) with
        | none => rfl
        | some k =>
          have hk := hsrc k (List.mem_cons_of_mem _ (by rw [← hot]; exact List.getElem_mem _))
          simp only [gval]
          exact call_val hc1 hk.1 (by omega)
    · intro s hs hs'
      simp only [List.length_cons] at hs'
      rw [hfr s hs (by omega), call_val hc1 hs (by omega)]
    · intro x hx; rw [hregs x hx, hreg1 x hx]
    · intro a h1 h2; rw [harr a h1 h2, hc1.arrays a h1 h2]
    · rw [hinp, hc1.inp]
    · rw [hout, hc1.out]

end Mathproof.Problem18ClaudeIMPGather20261001
end

-- Module 798/1686: Mathproof.Meta.Problem18FiniteLocusRecognition20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Mathproof.Problem18FiniteLocusRecognition20260930
open MvPolynomial
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedGeometricDimension20260930
open Mathproof.Problem18BoundedGeometricDescent20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18UniformMembershipCertificate20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18MacaulayCorrectness20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929
variable {N : Nat} {K : Type*} [Field K]

noncomputable def lowPowers (i : Fin N) (Q : Nat) : Submodule K (MvPolynomial (Fin N) K) :=
  Submodule.span K (Set.range fun j : Fin Q => (X i : MvPolynomial (Fin N) K)^j.val)

theorem lowPowers_degree (i : Fin N) (Q : Nat) {p : MvPolynomial (Fin N) K}
    (hp : p ∈ lowPowers i Q) : p.totalDegree ≤ Q := by
  induction hp using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      simpa only [totalDegree_X_pow] using Nat.le_of_lt j.isLt
  | zero => simp
  | add x y hx hy ihx ihy => exact (totalDegree_add x y).trans (max_le ihx ihy)
  | smul c x hx ih => exact (totalDegree_smul_le c x).trans ih

theorem lowPowers_quotient (I : Ideal (MvPolynomial (Fin N) K)) (i : Fin N) (Q : Nat) :
    (lowPowers (K := K) i Q).map (Ideal.Quotient.mkₐ K I).toLinearMap =
      Submodule.span K (Set.range fun j : Fin Q => (Ideal.Quotient.mk I (X i))^j.val) := by
  rw [lowPowers,Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image,Set.mem_range,AlgHom.toLinearMap_apply]
  constructor
  · rintro ⟨p,⟨j,rfl⟩,rfl⟩
    exact ⟨j,by simp⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(X i)^j.val,⟨j,rfl⟩,by simp⟩

theorem coordinate_relations_of_finrank_bound (I : Ideal (MvPolynomial (Fin N) K))
    [FiniteDimensional K ((MvPolynomial (Fin N) K) ⧸ I)] (Q : Nat)
    (hdim : Module.finrank K ((MvPolynomial (Fin N) K) ⧸ I) ≤ Q) :
    ∀ i : Fin N, ∃ p ∈ lowPowers (K := K) i Q, (X i)^Q-p ∈ I := by
  intro i
  let x := Ideal.Quotient.mk I (X i)
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have hm := hx.mem_span_pow (y := x^Q) ⟨Polynomial.X^Q,by simp⟩
  have hmin : (minpoly K x).natDegree ≤ Q := (minpoly.natDegree_le x).trans hdim
  have hspan : x^Q ∈ Submodule.span K (Set.range fun j : Fin Q => x^j.val) := by
    apply (Submodule.span_mono ?_) hm
    rintro y ⟨j,rfl⟩
    exact ⟨⟨j.val,lt_of_lt_of_le j.isLt hmin⟩,rfl⟩
  rw [← lowPowers_quotient I i Q] at hspan
  obtain ⟨p,hp,heq⟩ := hspan
  refine ⟨p,hp,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change Ideal.Quotient.mk I ((X i)^Q-p) = 0
  simp only [map_sub,map_pow]
  exact sub_eq_zero.mpr heq.symm

/-- Original-ideal relations of fixed degree are exactly bounded Macaulay relations. -/
theorem coordinate_relation_iff_macaulay
    (F : Finset (MvPolynomial (Fin N) K)) (d Q : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (i : Fin N) :
    (∃ p ∈ lowPowers (K := K) i Q, (X i)^Q-p ∈ generatedIdeal (F : Set (MvPolynomial (Fin N) K))) ↔
      (X i)^Q ∈ macaulaySpan (F : Set (MvPolynomial (Fin N) K)) (2*d*2^(controlledDepth N d)+Q) ⊔ lowPowers i Q := by
  constructor
  · rintro ⟨p,hp,hrel⟩
    have hdeg : ((X i)^Q-p).totalDegree ≤ Q :=
      (totalDegree_sub _ _).trans (max_le
        (by simp only [totalDegree_X_pow,le_refl])
        (lowPowers_degree i Q hp))
    have hmac := (mem_ideal_iff_uniform_macaulay F d hF ((X i)^Q-p)).mp hrel
    exact Submodule.mem_sup.mpr ⟨(X i)^Q-p,
      macaulaySpan_mono (Nat.add_le_add_left hdeg _) hmac,p,hp,sub_add_cancel _ _⟩
  · rintro h
    obtain ⟨a,ha,p,hp,heq⟩ := Submodule.mem_sup.mp h
    refine ⟨p,hp,?_⟩
    have hrel := macaulaySpan_le_ideal (F : Set (MvPolynomial (Fin N) K)) (2*d*2^(controlledDepth N d)+Q) ha
    have heq' : (X i)^Q-p = a := by rw [← heq]; abel
    change a ∈ generatedIdeal (F : Set (MvPolynomial (Fin N) K)) at hrel
    rw [heq']
    exact hrel

/-- A raw coefficient row for a coordinate power; the executable path uses no polynomial
object or noncomputable algebra operation. -/
def powerRow (B : Nat) (i : Fin N) (j : Nat) : Vector K (boundedExponents N B).length :=
  Vector.ofFn fun a => if (boundedExponents N B)[a.val] =
    functionToExponent (fun k => if k = i then j else 0) then 1 else 0

def lowPowerRows (B : Nat) (i : Fin N) (Q : Nat) : List (Vector K (boundedExponents N B).length) :=
  (List.range Q).map (powerRow B i)

def coordinateFiniteCheck [DecidableEq K] (d Q : Nat)
    (vs : List (DenseInput N d K)) (i : Fin N) : Bool × Nat :=
  let E := 2*d*2^(controlledDepth N d)+Q
  spanCheck (macaulayRows d E vs ++ lowPowerRows (d+E) i Q) (powerRow (d+E) i Q)

theorem powerRow_read (B : Nat) (i : Fin N) (j : Nat) :
    read (powerRow (K := K) B i j) = observePolynomial B ((X i)^j) := by
  classical
  have hexp : functionToExponent (fun k : Fin N => if k = i then j else 0) =
      Finsupp.single i j := by
    ext k
    change (if k = i then j else 0) = (Finsupp.single i j) k
    simp [Finsupp.single_apply,eq_comm]
  rw [powerRow,read_ofFn]
  simp only [hexp]
  funext a
  simp [observePolynomial,coeff_X_pow,eq_comm]

theorem lowPowerRows_span (B : Nat) (i : Fin N) (Q : Nat) :
    rowSpan (K := K) ((lowPowerRows B i Q).map read) =
      (lowPowers (K := K) i Q).map (observePolynomial B) := by
  rw [lowPowers,Submodule.map_span,rowSpan]
  congr 1
  ext y
  simp only [lowPowerRows,List.mem_map,List.mem_range,Set.mem_setOf_eq,
    Set.mem_image,Set.mem_range]
  constructor
  · rintro ⟨v,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨(X i)^j,⟨⟨j,hj⟩,rfl⟩,(powerRow_read B i j).symm⟩
  · rintro ⟨p,⟨j,rfl⟩,rfl⟩
    exact ⟨powerRow B i j.val,⟨j.val,j.isLt,rfl⟩,powerRow_read B i j.val⟩

theorem valid_inputs_degree (d : Nat) (vs : List (DenseInput N d K))
    (fs : List (MvPolynomial (Fin N) K)) (hv : List.Forall₂ (ValidDenseInput d) vs fs) :
    ∀ f ∈ fs, f.totalDegree ≤ d := by
  induction hv with
  | nil => simp
  | @cons v f vs fs hv hvs ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hv.1
      · exact ih p hp

theorem coordinateFiniteCheck_correct [DecidableEq K] (d Q : Nat)
    (vs : List (DenseInput N d K)) (fs : List (MvPolynomial (Fin N) K))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs) (i : Fin N) :
    (coordinateFiniteCheck d Q vs i).1 = true ↔
      ∃ p ∈ lowPowers (K := K) i Q, (X i)^Q-p ∈ generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin N) K)) := by
  classical
  let E := 2*d*2^(controlledDepth N d)+Q
  let S := macaulaySpan (fs.toFinset : Set (MvPolynomial (Fin N) K)) E ⊔ lowPowers i Q
  have hF : ∀ f ∈ fs.toFinset, f.totalDegree ≤ d :=
    fun f hf => valid_inputs_degree d vs fs hv f (List.mem_toFinset.mp hf)
  have hmac : rowSpan (K := K) ((macaulayRows d E vs).map read) =
      (macaulaySpan (fs.toFinset : Set (MvPolynomial (Fin N) K)) E).map (observePolynomial (d+E)) := by
    rw [macaulayRows_read d E vs fs hv,← polynomialRows_span E fs]
    simp only [rowSpan,Submodule.map_span]
    congr 1
    ext y
    simp
  have hrows : rowSpan (K := K)
      ((macaulayRows d E vs ++ lowPowerRows (d+E) i Q).map read) =
        S.map (observePolynomial (d+E)) := by
    rw [List.map_append]
    have happ : ∀ (a b : List (Fin (boundedExponents N (d+E)).length → K)),
        rowSpan (K := K) (a++b) = rowSpan (K := K) a ⊔ rowSpan (K := K) b := by
      intro a b
      simp only [rowSpan,List.mem_append,Set.setOf_or,Submodule.span_union]
    rw [happ,hmac,lowPowerRows_span,← Submodule.map_sup]
  have hdegree : ∀ p ∈ S, p.totalDegree ≤ d+E := by
    intro p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
    apply (totalDegree_add _ _).trans
    exact max_le (macaulay_span_degree (N := N) (K := K) d E (fs.toFinset : Set (MvPolynomial (Fin N) K)) hF (p := a) ha)
      ((lowPowers_degree i Q hb).trans (by dsimp [E]; omega))
  change (spanCheck (macaulayRows d E vs ++ lowPowerRows (d+E) i Q)
    (powerRow (d+E) i Q)).1 = true ↔ _
  rw [spanCheck_iff,powerRow_read,hrows,coordinate_relation_iff_macaulay fs.toFinset d Q hF i]
  change observePolynomial (d+E) ((X i)^Q) ∈ S.map (observePolynomial (d+E)) ↔ (X i)^Q ∈ S
  constructor
  · rintro ⟨p,hp,heq⟩
    have heqp := observePolynomial_injective_bounded (d+E) p ((X i)^Q) (hdegree p hp)
      (by rw [totalDegree_X_pow]; dsimp [E]; omega) heq
    rw [← heqp]
    exact hp
  · intro hp
    exact ⟨_,hp,rfl⟩

end Mathproof.Problem18FiniteLocusRecognition20260930
end

-- Module 801/1686: Mathproof.Meta.Problem18Claude.Problem18FiniteParameterDecision20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18FiniteParameterDecision20261001

/-! Item 9 (decision route): rational nonemptiness of a finite parameter locus.

For dense inputs whose geometric zero set is finite, compute for every coordinate a monic
eliminant `m_i(X_i)` in the ideal (bounded Macaulay certificate), compute `X^Q mod m_i` by
repeated squaring on residue vectors with an explicit field-operation counter, adjoin the
equations `r_i(X_i) - X_i`, and run the existing Nullstellensatz test. Geometric roots of the
new system are exactly the rational roots of the old one. Soundness needs no finiteness;
finiteness is used only to guarantee that every eliminant certificate is found. No radicality
assumption: nilpotents, empty loci and the zero algebra are covered by the same statements. -/

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18MacaulayCorrectness20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18FiniteLocusRecognition20260930
open Mathproof.Problem18EffectiveEliminationBackend20261001
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929
open Mathproof.Problem18BinaryPower20260930 (bitsValue bitsValue_bits)
open scoped BigOperators

variable {k : Type*} [Field k] [DecidableEq k] {M : ℕ}

/-! ### Residue arithmetic modulo a monic polynomial `X^D + Σ_{j<D} cs_j X^j` -/

/-- Total vector access with zero default. -/
def vget {n : ℕ} (v : Vector k n) (j : ℕ) : k := if h : j < n then v[j] else 0

theorem vget_ofFn {n : ℕ} (f : Fin n → k) (j : ℕ) :
    vget (Vector.ofFn f) j = if h : j < n then f ⟨j, h⟩ else 0 := by
  by_cases h : j < n <;> simp [vget, h]

/-- Explicit bounded loop summing the per-entry operation counters of a materialized vector. -/
def costSum {α : Type*} {n : ℕ} (es : Vector (α × ℕ) n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => costSum es j + (if h : j < n then es[j].2 else 0)

/-- Materialize a vector; each entry returns its value together with the number of field
operations its own code executed, and the counter is the loop sum of those counters. -/
def countedOfFn {α : Type*} (n : ℕ) (f : Fin n → α × ℕ) : Vector α n × ℕ :=
  let es := Vector.ofFn f
  (es.map Prod.fst, costSum es n)

theorem countedOfFn_fst {α : Type*} (n : ℕ) (f : Fin n → α × ℕ) :
    (countedOfFn n f).1 = Vector.ofFn fun i => (f i).1 := by
  ext i hi
  simp [countedOfFn]

theorem vget_countedOfFn {n : ℕ} (f : Fin n → k × ℕ) (j : ℕ) :
    vget (countedOfFn n f).1 j = if h : j < n then (f ⟨j, h⟩).1 else 0 := by
  rw [countedOfFn_fst, vget_ofFn]

theorem costSum_const {α : Type*} {n : ℕ} (es : Vector (α × ℕ) n) (c : ℕ)
    (hc : ∀ i : Fin n, es[i.val].2 = c) (j : ℕ) (hj : j ≤ n) : costSum es j = j * c := by
  induction j with
  | zero => simp [costSum]
  | succ j ih =>
    rw [costSum, ih (by omega), dif_pos (by omega : j < n), hc ⟨j, by omega⟩]
    ring

theorem countedOfFn_cost {α : Type*} (n : ℕ) (f : Fin n → α × ℕ) (c : ℕ)
    (hc : ∀ i, (f i).2 = c) : (countedOfFn n f).2 = n * c :=
  costSum_const _ c (fun i => by simp [hc]) n le_rfl

theorem countedOfFn_cost_pair {α : Type*} (n : ℕ) (g : Fin n → α) (c : ℕ) :
    (countedOfFn n (fun i => (g i, c))).2 = n * c :=
  countedOfFn_cost n _ c (fun _ => rfl)

/-- Coefficient vector of a polynomial of degree `< D`. -/
noncomputable def residuePoly {D : ℕ} (v : Vector k D) : Polynomial k :=
  ∑ j ∈ Finset.range D, Polynomial.C (vget v j) * Polynomial.X ^ j

/-- The monic modulus with low coefficients `cs`. -/
noncomputable def modulus {D : ℕ} (cs : Vector k D) : Polynomial k :=
  Polynomial.X ^ D + residuePoly cs

noncomputable abbrev residueMap {D : ℕ} (cs : Vector k D) :
    Polynomial k →+* Polynomial k ⧸ Ideal.span {modulus cs} :=
  Ideal.Quotient.mk _

theorem residuePoly_coeff {D : ℕ} (v : Vector k D) (n : ℕ) :
    (residuePoly v).coeff n = if n < D then vget v n else 0 := by
  rw [residuePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem residueMap_modulus {D : ℕ} (cs : Vector k D) : residueMap cs (modulus cs) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem aeval_residuePoly {D : ℕ} {A : Type*} [CommRing A] [Algebra k A] (x : A) (v : Vector k D) :
    Polynomial.aeval x (residuePoly v) = ∑ j ∈ Finset.range D, vget v j • x ^ j := by
  unfold residuePoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]

/-- Multiplication by `X` modulo the modulus: each entry executes one multiplication and one
subtraction, counted per entry. -/
def mulX {D : ℕ} (cs w : Vector k D) : Vector k D × ℕ :=
  countedOfFn D fun j : Fin D =>
    ((if j.val = 0 then 0 else vget w (j.val - 1)) - vget cs j.val * vget w (D - 1), 2)

theorem mulX_spec {D : ℕ} (hD : 0 < D) (cs w : Vector k D) :
    residuePoly (mulX cs w).1 =
      Polynomial.X * residuePoly w - Polynomial.C (vget w (D - 1)) * modulus cs := by
  ext n
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, modulus, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, residuePoly_coeff, residuePoly_coeff]
  simp only [mulX, vget_countedOfFn]
  rcases n with _ | n
  · rw [Polynomial.coeff_X_mul_zero]
    have h0 : (0 : ℕ) ≠ D := by omega
    have h0' : D ≠ 0 := by omega
    simp [hD, h0, h0'] <;> ring
  · rw [Polynomial.coeff_X_mul, residuePoly_coeff]
    rcases lt_trichotomy (n + 1) D with h | h | h
    · have hn : n < D := by omega
      have hne : n + 1 ≠ D := by omega
      simp [h, hn, hne] <;> ring
    · subst h
      simp
    · have hn : ¬ n < D := by omega
      have hlt : ¬ n + 1 < D := by omega
      have hne : n + 1 ≠ D := by omega
      simp [hn, hlt, hne]

theorem mulX_map {D : ℕ} (hD : 0 < D) (cs w : Vector k D) :
    residueMap cs (residuePoly (mulX cs w).1) =
      residueMap cs Polynomial.X * residueMap cs (residuePoly w) := by
  rw [mulX_spec hD, map_sub, map_mul, map_mul, residueMap_modulus, mul_zero, sub_zero]

theorem mulX_cost {D : ℕ} (cs w : Vector k D) : (mulX cs w).2 = 2 * D := by
  simp only [mulX, countedOfFn_cost_pair]
  ring

theorem residuePoly_zero (D : ℕ) : residuePoly (Vector.ofFn fun _ : Fin D => (0 : k)) = 0 := by
  ext n
  rw [residuePoly_coeff, vget_ofFn, Polynomial.coeff_zero]
  simp

theorem residuePoly_combine {D : ℕ} (a b : Vector k D) (s : k) :
    residuePoly (countedOfFn D fun l : Fin D => (vget a l.val + s * vget b l.val, 2)).1 =
      residuePoly a + Polynomial.C s * residuePoly b := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, residuePoly_coeff, residuePoly_coeff,
    residuePoly_coeff, vget_countedOfFn]
  by_cases h : n < D <;> simp [h]

/-- Product of residues: `Σ_j q_j (X^j p mod m)`, each step `4D` field operations. -/
def mulLoop {D : ℕ} (cs p q : Vector k D) : ℕ → Vector k D × Vector k D × ℕ
  | 0 => (Vector.ofFn fun _ => 0, p, 0)
  | j + 1 =>
    let r := mulLoop cs p q j
    let c := mulX cs r.2.1
    let a := countedOfFn D (fun l : Fin D => (vget r.1 l.val + vget q j * vget r.2.1 l.val, 2))
    (a.1, c.1, r.2.2 + c.2 + a.2)

def mulMod {D : ℕ} (cs p q : Vector k D) : Vector k D × ℕ :=
  let r := mulLoop cs p q D
  (r.1, r.2.2)

theorem mulLoop_spec {D : ℕ} (hD : 0 < D) (cs p q : Vector k D) (j : ℕ) :
    residueMap cs (residuePoly (mulLoop cs p q j).1) =
        residueMap cs (residuePoly p) *
          residueMap cs (∑ l ∈ Finset.range j, Polynomial.C (vget q l) * Polynomial.X ^ l) ∧
      residueMap cs (residuePoly (mulLoop cs p q j).2.1) =
        residueMap cs (residuePoly p) * residueMap cs Polynomial.X ^ j := by
  induction j with
  | zero =>
    constructor
    · simp only [mulLoop, residuePoly_zero, map_zero, Finset.range_zero, Finset.sum_empty,
        mul_zero]
    · simp only [mulLoop, pow_zero, mul_one]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [mulLoop]
    constructor
    · rw [residuePoly_combine, map_add, map_mul, ih1, ih2, Finset.sum_range_succ, map_add,
        map_mul, map_pow]
      ring
    · rw [mulX_map hD, ih2]
      ring

theorem mulMod_spec {D : ℕ} (hD : 0 < D) (cs p q : Vector k D) :
    residueMap cs (residuePoly (mulMod cs p q).1) =
      residueMap cs (residuePoly p) * residueMap cs (residuePoly q) :=
  (mulLoop_spec hD cs p q D).1

theorem mulLoop_cost {D : ℕ} (cs p q : Vector k D) (j : ℕ) :
    (mulLoop cs p q j).2.2 = 4 * D * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mulLoop, mulX_cost, ih, countedOfFn_cost_pair]
    ring

theorem mulMod_cost {D : ℕ} (cs p q : Vector k D) : (mulMod cs p q).2 = 4 * D * D :=
  mulLoop_cost cs p q D

/-- The residue of `1`. -/
def oneVec (D : ℕ) : Vector k D := Vector.ofFn fun j => if j.val = 0 then 1 else 0

theorem residuePoly_one {D : ℕ} (hD : 0 < D) : residuePoly (oneVec (k := k) D) = 1 := by
  ext n
  rw [residuePoly_coeff, Polynomial.coeff_one, oneVec, vget_ofFn]
  by_cases h0 : n = 0
  · subst h0
    simp [hD]
  · simp [h0]

/-- Binary powering of a residue; the counter adds every executed field operation. -/
def powBits {D : ℕ} (cs x : Vector k D) : List Bool → Vector k D × ℕ
  | [] => (oneVec D, 0)
  | b :: bs =>
    let r := powBits cs x bs
    let s := mulMod cs r.1 r.1
    if b then
      let t := mulMod cs s.1 x
      (t.1, r.2 + s.2 + t.2)
    else (s.1, r.2 + s.2)

theorem powBits_spec {D : ℕ} (hD : 0 < D) (cs x : Vector k D) (bs : List Bool) :
    residueMap cs (residuePoly (powBits cs x bs).1) =
      residueMap cs (residuePoly x) ^ bitsValue bs := by
  induction bs with
  | nil => simp only [powBits, residuePoly_one hD, map_one, bitsValue, pow_zero]
  | cons b bs ih =>
    cases b
    · simp only [powBits, Bool.false_eq_true, ↓reduceIte]
      rw [mulMod_spec hD, ih, bitsValue, Nat.bit_false_apply]
      ring
    · simp only [powBits, eq_self_iff_true, ↓reduceIte, if_true]
      rw [mulMod_spec hD, mulMod_spec hD, ih, bitsValue, Nat.bit_true_apply]
      ring

theorem powBits_cost {D : ℕ} (cs x : Vector k D) (bs : List Bool) :
    (powBits cs x bs).2 ≤ bs.length * (8 * D * D) := by
  induction bs with
  | nil => simp [powBits]
  | cons b bs ih =>
    cases b
    · simp only [powBits, Bool.false_eq_true, ↓reduceIte, mulMod_cost, List.length_cons]
      nlinarith [ih, Nat.zero_le (D * D)]
    · simp only [powBits, eq_self_iff_true, ↓reduceIte, if_true, mulMod_cost, List.length_cons]
      nlinarith [ih, Nat.zero_le (D * D)]

/-- `X^Q` modulo the modulus, by repeated squaring of the residue of `X`. -/
def frobeniusResidue {D : ℕ} (cs : Vector k D) (Q : ℕ) : Vector k D × ℕ :=
  let x := mulX cs (oneVec D)
  let r := powBits cs x.1 Q.bits
  (r.1, x.2 + r.2)

theorem frobeniusResidue_spec {D : ℕ} (hD : 0 < D) (cs : Vector k D) (Q : ℕ) :
    residueMap cs (residuePoly (frobeniusResidue cs Q).1) = residueMap cs Polynomial.X ^ Q := by
  simp only [frobeniusResidue]
  rw [powBits_spec hD, mulX_map hD, residuePoly_one hD, map_one, mul_one, bitsValue_bits]

theorem frobeniusResidue_cost {D : ℕ} (cs : Vector k D) (Q : ℕ) :
    (frobeniusResidue cs Q).2 ≤ 2 * D + Nat.size Q * (8 * D * D) := by
  simp only [frobeniusResidue, mulX_cost]
  have h := powBits_cost cs (mulX cs (oneVec D)).1 Q.bits
  rw [Nat.size_eq_bits_len] at h
  exact Nat.add_le_add_left h _

/-- At any root of the modulus, the computed residue evaluates to the `Q`-th power. -/
theorem frobenius_eval {D : ℕ} (hD : 0 < D) (cs : Vector k D) (Q : ℕ) {A : Type*} [CommRing A]
    [Algebra k A] (t : A) (ht : Polynomial.aeval t (modulus cs) = 0) :
    Polynomial.aeval t (residuePoly (frobeniusResidue cs Q).1) = t ^ Q := by
  have h := frobeniusResidue_spec hD cs Q
  rw [← map_pow] at h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have h2 := congrArg (Polynomial.aeval t) hg
  rw [map_sub, map_mul, ht, zero_mul, map_pow, Polynomial.aeval_X, sub_eq_zero] at h2
  exact h2

/-! ### Coordinate eliminants from bounded Macaulay certificates -/

/-- Uniform eliminant degree; `max 1` removes the `D = 0` corner. -/
def eliminantDegree (M d : ℕ) : ℕ := max 1 ((d * 2 ^ controlledDepth M d) ^ M)

def eliminantShift (M d : ℕ) : ℕ := 2 * d * 2 ^ controlledDepth M d + eliminantDegree M d

def frobeniusDegree (M d : ℕ) : ℕ := max d (eliminantDegree M d)

theorem eliminantDegree_pos (M d : ℕ) : 0 < eliminantDegree M d :=
  lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

theorem degree_le_shift (M d : ℕ) : eliminantDegree M d ≤ d + eliminantShift M d :=
  (Nat.le_add_left (eliminantDegree M d) (2 * d * 2 ^ controlledDepth M d)).trans
    (Nat.le_add_left _ d)

abbrev eliminantRows (d : ℕ) (vs : List (DenseInput M d k)) (i : Fin M) :
    List (Vector k (boundedExponents M (d + eliminantShift M d)).length) :=
  macaulayRows d (eliminantShift M d) vs ++
    lowPowerRows (d + eliminantShift M d) i (eliminantDegree M d)

/-- Gaussian elimination with coordinates for `X_i^D` against Macaulay rows and lower powers. -/
def eliminantCertificate (d : ℕ) (vs : List (DenseInput M d k)) (i : Fin M) :
    CertificateResult k (eliminantRows d vs i).length :=
  arrayCertificate (eliminantRows d vs i)
    (powerRow (d + eliminantShift M d) i (eliminantDegree M d))

/-- Low coefficients `-c_{R+e}` of the monic eliminant. -/
def lowCoefficients (D R : ℕ) {n : ℕ} (c : Vector k n) : Vector k D × ℕ :=
  countedOfFn D fun e => (- vget c (R + e.val), 1)

theorem lowCoefficients_cost (D R : ℕ) {n : ℕ} (c : Vector k n) :
    (lowCoefficients D R c).2 = D := by
  simp only [lowCoefficients, countedOfFn_cost_pair, mul_one]

def eliminantCoefficients (d : ℕ) (vs : List (DenseInput M d k)) (i : Fin M) :
    Vector k (eliminantDegree M d) :=
  (lowCoefficients (eliminantDegree M d) (macaulayRows d (eliminantShift M d) vs).length
    (eliminantCertificate d vs i).coefficients).1

theorem eliminantCertificate_member (d : ℕ) (vs : List (DenseInput M d k)) (i : Fin M) :
    (eliminantCertificate d vs i).member =
      (coordinateFiniteCheck d (eliminantDegree M d) vs i).1 := rfl

noncomputable def eliminantRowPoly (d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (i : Fin M) (j : ℕ) : MvPolynomial (Fin M) k :=
  if j < (macaulayRows d (eliminantShift M d) vs).length then
    (polynomialRows (eliminantShift M d) fs).getD j 0
  else X i ^ (j - (macaulayRows d (eliminantShift M d) vs).length)

theorem eliminant_row (d : ℕ) (vs : List (DenseInput M d k)) (fs : List (MvPolynomial (Fin M) k))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs) (i : Fin M)
    (j : Fin (eliminantRows d vs i).length) :
    rowFamily (eliminantRows d vs i) j =
      observePolynomial (d + eliminantShift M d) (eliminantRowPoly d vs fs i j.val) := by
  unfold eliminantRowPoly
  by_cases h : j.val < (macaulayRows d (eliminantShift M d) vs).length
  · rw [if_pos h]
    refine Eq.trans ?_ (polynomialRows_observation d (eliminantShift M d) vs fs hv ⟨j.val, h⟩)
    simp only [rowFamily, eliminantRows, List.getElem_append_left h, Fin.val_mk]
  · rw [if_neg h]
    simp only [rowFamily, eliminantRows, List.getElem_append_right (Nat.le_of_not_lt h),
      lowPowerRows, List.getElem_map, List.getElem_range]
    exact powerRow_read _ _ _

theorem eliminant_identity (d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (i : Fin M) (h : (eliminantCertificate d vs i).member = true) :
    observePolynomial (d + eliminantShift M d)
        (∑ j ∈ Finset.range ((macaulayRows d (eliminantShift M d) vs).length + eliminantDegree M d),
          vget (eliminantCertificate d vs i).coefficients j • eliminantRowPoly d vs fs i j) =
      observePolynomial (d + eliminantShift M d) (X i ^ eliminantDegree M d) := by
  have hc := arrayCertificate_coefficients (eliminantRows d vs i)
    (powerRow (d + eliminantShift M d) i (eliminantDegree M d)) h
  rw [powerRow_read] at hc
  rw [← hc, map_sum]
  have hlen : (eliminantRows d vs i).length =
      (macaulayRows d (eliminantShift M d) vs).length + eliminantDegree M d := by
    simp only [eliminantRows, List.length_append, lowPowerRows, List.length_map, List.length_range]
  rw [← hlen, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, eliminant_row d vs fs hv i j]
  congr 1
  unfold vget
  exact dif_pos j.isLt

noncomputable def macaulayPart (d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (i : Fin M) : MvPolynomial (Fin M) k :=
  ∑ j ∈ Finset.range (macaulayRows d (eliminantShift M d) vs).length,
    vget (eliminantCertificate d vs i).coefficients j • (polynomialRows (eliminantShift M d) fs).getD j 0

noncomputable def lowPart (d : ℕ) (vs : List (DenseInput M d k)) (i : Fin M) :
    MvPolynomial (Fin M) k :=
  ∑ e ∈ Finset.range (eliminantDegree M d),
    vget (eliminantCertificate d vs i).coefficients
      ((macaulayRows d (eliminantShift M d) vs).length + e) • X i ^ e

theorem eliminant_split (d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (i : Fin M) :
    ∑ j ∈ Finset.range ((macaulayRows d (eliminantShift M d) vs).length + eliminantDegree M d),
        vget (eliminantCertificate d vs i).coefficients j • eliminantRowPoly d vs fs i j =
      macaulayPart d vs fs i + lowPart d vs i := by
  rw [Finset.sum_range_add, macaulayPart, lowPart]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [eliminantRowPoly, if_pos (Finset.mem_range.mp hj)]
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [eliminantRowPoly, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

/-- A passed certificate yields a monic univariate eliminant in the actual ideal. -/
theorem eliminant_mem (d : ℕ) (vs : List (DenseInput M d k)) (fs : List (MvPolynomial (Fin M) k))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs) (i : Fin M)
    (h : (eliminantCertificate d vs i).member = true) :
    Polynomial.aeval (X i : MvPolynomial (Fin M) k) (modulus (eliminantCoefficients d vs i)) ∈
      generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k)) := by
  have hF : ∀ f ∈ (fs.toFinset : Set (MvPolynomial (Fin M) k)), f.totalDegree ≤ d :=
    fun f hf => valid_inputs_degree d vs fs hv f (List.mem_toFinset.mp (Finset.mem_coe.mp hf))
  have hS1 : macaulayPart d vs fs i ∈
      macaulaySpan (fs.toFinset : Set (MvPolynomial (Fin M) k)) (eliminantShift M d) := by
    rw [macaulayPart]
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (polynomialRow_mem (eliminantShift M d) fs j))
  have hS2 : lowPart d vs i ∈ lowPowers (K := k) i (eliminantDegree M d) := by
    rw [lowPart]
    refine Submodule.sum_mem _ (fun e he => Submodule.smul_mem _ _ ?_)
    unfold lowPowers
    exact Submodule.subset_span ⟨⟨e, Finset.mem_range.mp he⟩, rfl⟩
  have heq : X i ^ eliminantDegree M d = macaulayPart d vs fs i + lowPart d vs i := by
    apply observePolynomial_injective_bounded (d + eliminantShift M d)
    · rw [totalDegree_X_pow]
      exact degree_le_shift M d
    · exact (totalDegree_add _ _).trans (max_le
        (macaulay_span_degree d (eliminantShift M d) _ hF hS1)
        ((lowPowers_degree i (eliminantDegree M d) hS2).trans (degree_le_shift M d)))
    · rw [← eliminant_split d vs fs i]
      exact (eliminant_identity d vs fs hv i h).symm
  have hlow : ∑ e ∈ Finset.range (eliminantDegree M d),
      vget (eliminantCoefficients d vs i) e • (X i : MvPolynomial (Fin M) k) ^ e =
        - lowPart d vs i := by
    rw [lowPart, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [eliminantCoefficients, lowCoefficients, vget_countedOfFn,
      dif_pos (Finset.mem_range.mp he)]
    exact neg_smul _ _
  have hmod : Polynomial.aeval (X i : MvPolynomial (Fin M) k)
      (modulus (eliminantCoefficients d vs i)) = macaulayPart d vs fs i := by
    rw [modulus, map_add, map_pow, Polynomial.aeval_X, aeval_residuePoly, hlow, heq]
    ring
  rw [hmod]
  exact macaulaySpan_le_ideal (N := M) (K := k) (fs.toFinset : Set (MvPolynomial (Fin M) k))
    (eliminantShift M d) hS1

/-- Under finiteness of the geometric locus, every eliminant certificate is found. -/
theorem gate_of_finite {L : Type*} [Field L] [Algebra k L] [IsAlgClosed L]
    [Algebra.IsAlgebraic k L] (d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hfin : (zeroLocus L (generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k)))).Finite)
    (i : Fin M) : (eliminantCertificate d vs i).member = true := by
  rw [eliminantCertificate_member, coordinateFiniteCheck_correct d _ vs fs hv i]
  have hF : ∀ f ∈ fs.toFinset, f.totalDegree ≤ d :=
    fun f hf => valid_inputs_degree d vs fs hv f (List.mem_toFinset.mp hf)
  letI := Mathproof.Problem18BoundedGeometricDescent20260930.finiteDimensional_of_finite_geometric_locus
    (K := k) (L := L) _ hfin
  exact coordinate_relations_of_finrank_bound _ _
    ((Mathproof.Problem18BoundedGeometricDimension20260930.finite_geometric_quotient_uniform_finrank
      (K := k) (L := L) fs.toFinset d hF hfin).trans (le_max_right _ _)) i

/-! ### Frobenius rows, the closed system, and the decision -/

/-- Explicit loop for one entry of the row of `r(X_i)`: `e` multiply-add steps. -/
def rowEntryLoop (B : ℕ) (i : Fin M) {D : ℕ} (r : Vector k D)
    (a : Fin (boundedExponents M B).length) : ℕ → k × ℕ
  | 0 => (0, 0)
  | e + 1 =>
    let t := rowEntryLoop B i r a e
    (t.1 + vget r e * read (powerRow B i e) a, t.2 + 2)

/-- Dense row of `r(X_i) - X_i` with the executed field-operation counter. -/
def frobeniusRowCounted (B D : ℕ) (i : Fin M) (r : Vector k D) : DenseInput M B k × ℕ :=
  countedOfFn _ fun a =>
    let t := rowEntryLoop B i r a D
    (t.1 - read (powerRow B i 1) a, t.2 + 1)

def frobeniusRow (B D : ℕ) (i : Fin M) (r : Vector k D) : DenseInput M B k :=
  (frobeniusRowCounted B D i r).1

theorem rowEntryLoop_value (B : ℕ) (i : Fin M) {D : ℕ} (r : Vector k D)
    (a : Fin (boundedExponents M B).length) (e : ℕ) :
    (rowEntryLoop B i r a e).1 = ∑ j ∈ Finset.range e, vget r j * read (powerRow B i j) a := by
  induction e with
  | zero => simp [rowEntryLoop]
  | succ e ih => simp only [rowEntryLoop, ih, Finset.sum_range_succ]

theorem rowEntryLoop_cost (B : ℕ) (i : Fin M) {D : ℕ} (r : Vector k D)
    (a : Fin (boundedExponents M B).length) (e : ℕ) : (rowEntryLoop B i r a e).2 = 2 * e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [rowEntryLoop, ih]
    ring

theorem frobeniusRowCounted_cost (B D : ℕ) (i : Fin M) (r : Vector k D) :
    (frobeniusRowCounted B D i r).2 = (B + 1) ^ M * (2 * D + 1) := by
  unfold frobeniusRowCounted
  rw [countedOfFn_cost _ _ (2 * D + 1), boundedExponents_length]
  intro a
  simp only [rowEntryLoop_cost]

noncomputable def frobeniusPoly (i : Fin M) {D : ℕ} (r : Vector k D) : MvPolynomial (Fin M) k :=
  Polynomial.aeval (X i : MvPolynomial (Fin M) k) (residuePoly r) - X i

theorem frobeniusRow_read (B D : ℕ) (i : Fin M) (r : Vector k D) :
    read (frobeniusRow B D i r) = observePolynomial B (frobeniusPoly i r) := by
  rw [frobeniusPoly, map_sub, aeval_residuePoly, map_sum]
  funext a
  simp only [frobeniusRow, frobeniusRowCounted, countedOfFn_fst, read_ofFn, rowEntryLoop_value,
    map_smul, powerRow_read, pow_one, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem frobeniusPoly_degree {D : ℕ} (hD : 0 < D) (i : Fin M) (r : Vector k D) :
    (frobeniusPoly i r).totalDegree ≤ D := by
  rw [frobeniusPoly, aeval_residuePoly]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · apply lowPowers_degree i D
    refine Submodule.sum_mem _ (fun e he => Submodule.smul_mem _ _ ?_)
    unfold lowPowers
    exact Submodule.subset_span ⟨⟨e, Finset.mem_range.mp he⟩, rfl⟩
  · rw [totalDegree_X]
    exact hD

theorem valid_of_read {B : ℕ} (v : DenseInput M B k) (p : MvPolynomial (Fin M) k)
    (hdeg : p.totalDegree ≤ B) (h : read v = observePolynomial B p) : ValidDenseInput B v p := by
  refine ⟨hdeg, fun a => ?_⟩
  have h1 := congrFun h a
  simp only [observePolynomial, LinearMap.coe_mk, AddHom.coe_mk] at h1
  exact h1

/-- Proved bound (not a charge) on the executed Frobenius-row counter. -/
def rowCharge (M d : ℕ) : ℕ := (frobeniusDegree M d + 1) ^ M * (2 * eliminantDegree M d + 1)

/-- One coordinate: certificate bit, Frobenius row, and executed field operations. Every
summand of the counter is returned by the code that performs the operations. -/
def coordinateStep (Q d : ℕ) (vs : List (DenseInput M d k)) (i : Fin M) :
    Bool × DenseInput M (frobeniusDegree M d) k × ℕ :=
  let c := eliminantCertificate d vs i
  let cs := lowCoefficients (eliminantDegree M d) (macaulayRows d (eliminantShift M d) vs).length
    c.coefficients
  let r := frobeniusResidue cs.1 Q
  let row := frobeniusRowCounted (frobeniusDegree M d) (eliminantDegree M d) i r.1
  (c.member, row.1, c.fieldOps + cs.2 + r.2 + row.2)

def coordinateSteps (Q d : ℕ) (vs : List (DenseInput M d k)) :
    List (Bool × DenseInput M (frobeniusDegree M d) k × ℕ) :=
  (List.finRange M).map (coordinateStep Q d vs)

/-- The Frobenius-closed dense system: lifted inputs and the rows `r_i(X_i) - X_i`. -/
def frobeniusSystem (Q d : ℕ) (vs : List (DenseInput M d k)) :
    List (DenseInput M (frobeniusDegree M d) k) :=
  vs.map (targetRow d (frobeniusDegree M d)) ++ (coordinateSteps Q d vs).map (fun s => s.2.1)

/-- Item 9 decision. Returns the answer and the executed field-operation count. -/
def finiteRationalDecide (Q d : ℕ) (vs : List (DenseInput M d k)) : Bool × ℕ :=
  let steps := coordinateSteps Q d vs
  let ops := (steps.map fun s => s.2.2).sum
  if steps.all (fun s => s.1) then
    let g := geometricFeasible (frobeniusDegree M d)
      (vs.map (targetRow d (frobeniusDegree M d)) ++ steps.map (fun s => s.2.1))
    (g.1, ops + g.2)
  else (false, ops)

noncomputable def frobeniusPolys (Q d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) : List (MvPolynomial (Fin M) k) :=
  fs ++ (List.finRange M).map fun i =>
    frobeniusPoly i (frobeniusResidue (eliminantCoefficients d vs i) Q).1

theorem frobeniusSystem_valid (Q d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput d) vs fs) :
    List.Forall₂ (ValidDenseInput (frobeniusDegree M d)) (frobeniusSystem Q d vs)
      (frobeniusPolys Q d vs fs) := by
  unfold frobeniusSystem frobeniusPolys
  have h1 : List.Forall₂ (ValidDenseInput (frobeniusDegree M d))
      (vs.map (targetRow d (frobeniusDegree M d))) fs := by
    rw [List.forall₂_map_left_iff]
    exact hv.imp (fun v f hvf => valid_of_read _ _ (hvf.1.trans (le_max_left _ _))
      (targetRow_correct d _ v f hvf))
  have h2 : List.Forall₂ (ValidDenseInput (frobeniusDegree M d))
      ((coordinateSteps Q d vs).map (fun s => s.2.1))
      ((List.finRange M).map fun i =>
        frobeniusPoly i (frobeniusResidue (eliminantCoefficients d vs i) Q).1) := by
    rw [coordinateSteps, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro i _
    exact valid_of_read _ _
      ((frobeniusPoly_degree (eliminantDegree_pos M d) i _).trans (le_max_right _ _))
      (frobeniusRow_read (frobeniusDegree M d) (eliminantDegree M d) i
        (frobeniusResidue (eliminantCoefficients d vs i) Q).1)
  exact List.rel_append h1 h2

theorem finiteRationalDecide_fst (Q d : ℕ) (vs : List (DenseInput M d k)) :
    (finiteRationalDecide Q d vs).1 =
      ((coordinateSteps Q d vs).all (fun s => s.1) &&
        (geometricFeasible (frobeniusDegree M d) (frobeniusSystem Q d vs)).1) := by
  by_cases h : (coordinateSteps Q d vs).all (fun s => s.1) = true
  · simp [finiteRationalDecide, frobeniusSystem, h]
  · simp [finiteRationalDecide, h]

theorem coordinateSteps_all (Q d : ℕ) (vs : List (DenseInput M d k)) :
    (coordinateSteps Q d vs).all (fun s => s.1) = true ↔
      ∀ i, (eliminantCertificate d vs i).member = true := by
  simp [coordinateSteps, coordinateStep]

/-! ### Rational descent -/

theorem aeval_generatedIdeal {L : Type*} [CommRing L] [Algebra k L] (x : Fin M → L)
    (fs : List (MvPolynomial (Fin M) k)) (hx : ∀ f ∈ fs, MvPolynomial.aeval x f = 0)
    (p : MvPolynomial (Fin M) k)
    (hp : p ∈ generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k))) :
    MvPolynomial.aeval x p = 0 := by
  have hle : generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k)) ≤
      RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    unfold generatedIdeal
    apply Ideal.span_le.mpr
    intro f hf
    exact RingHom.mem_ker.mpr (hx f (List.mem_toFinset.mp (Finset.mem_coe.mp hf)))
  exact RingHom.mem_ker.mp (hle hp)

theorem aeval_aeval_X {L : Type*} [CommRing L] [Algebra k L] (x : Fin M → L) (i : Fin M)
    (p : Polynomial k) :
    MvPolynomial.aeval x (Polynomial.aeval (X i : MvPolynomial (Fin M) k) p) =
      Polynomial.aeval (x i) p := by
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]

/-- An algebraic element fixed by `x ↦ x^|k|` lies in `k`. -/
theorem fixed_descends [Fintype k] {L : Type*} [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (x : L) (hx : x ^ Fintype.card k = x) : ∃ c : k, algebraMap k L c = x := by
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k (IntermediateField.adjoin k {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin k {x}) := Module.finite_of_finite (R := k)
  obtain ⟨c, hc⟩ := Mathproof.Problem18FiniteAlgebraSolver20260930.finite_field_fixed_descends
    (K := k) (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ : IntermediateField.adjoin k {x})
    (Subtype.ext (by simp [hx]))
  exact ⟨c, by simpa using congrArg Subtype.val hc⟩

/-- Geometric roots of the Frobenius-closed system are exactly the rational roots. -/
theorem frobeniusPolys_roots [Fintype k] {L : Type*} [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] (Q d : ℕ) (hQ : Q = Fintype.card k) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hpass : ∀ i, (eliminantCertificate d vs i).member = true) :
    (∃ x : Fin M → L, ∀ f ∈ frobeniusPolys Q d vs fs, MvPolynomial.aeval x f = 0) ↔
      ∃ y : Fin M → k, ∀ f ∈ fs, MvPolynomial.eval y f = 0 := by
  have hD := eliminantDegree_pos M d
  constructor
  · rintro ⟨x, hx⟩
    have hfs : ∀ f ∈ fs, MvPolynomial.aeval x f = 0 :=
      fun f hf => hx f (List.mem_append_left _ hf)
    have hfix : ∀ i, x i ^ Fintype.card k = x i := by
      intro i
      have hm : Polynomial.aeval (x i) (modulus (eliminantCoefficients d vs i)) = 0 := by
        rw [← aeval_aeval_X x i]
        exact aeval_generatedIdeal x fs hfs _ (eliminant_mem d vs fs hv i (hpass i))
      have hr := frobenius_eval hD (eliminantCoefficients d vs i) Q (x i) hm
      have hrow := hx (frobeniusPoly i (frobeniusResidue (eliminantCoefficients d vs i) Q).1)
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      rw [frobeniusPoly, map_sub, aeval_aeval_X, MvPolynomial.aeval_X, hr, sub_eq_zero] at hrow
      rw [← hQ]
      exact hrow
    choose y hy using fun i => fixed_descends (x i) (hfix i)
    refine ⟨y, fun f hf => ?_⟩
    have h0 := hfs f hf
    rw [show x = algebraMap k L ∘ y from funext fun i => (hy i).symm,
      MvPolynomial.aeval_algebraMap_apply] at h0
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).mp h0
  · rintro ⟨y, hy⟩
    refine ⟨algebraMap k L ∘ y, fun f hf => ?_⟩
    have hfs : ∀ g ∈ fs, MvPolynomial.aeval (algebraMap k L ∘ y) g = 0 := by
      intro g hg
      rw [MvPolynomial.aeval_algebraMap_apply]
      have hg0 : MvPolynomial.aeval y g = 0 := hy g hg
      rw [hg0, map_zero]
    rcases List.mem_append.mp hf with hf | hf
    · exact hfs f hf
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      have hm : Polynomial.aeval ((algebraMap k L ∘ y) i)
          (modulus (eliminantCoefficients d vs i)) = 0 := by
        rw [← aeval_aeval_X (algebraMap k L ∘ y) i]
        exact aeval_generatedIdeal _ fs hfs _ (eliminant_mem d vs fs hv i (hpass i))
      rw [frobeniusPoly, map_sub, aeval_aeval_X, MvPolynomial.aeval_X,
        frobenius_eval hD _ Q _ hm, hQ, Function.comp_apply, ← map_pow, FiniteField.pow_card,
        sub_self]

/-! ### Correctness -/

/-- Exact decision under the finiteness of the geometric locus (supplied by item 6). -/
theorem finiteRationalDecide_correct [Fintype k] {L : Type*} [Field L] [Algebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L] (Q d : ℕ) (hQ : Q = Fintype.card k)
    (vs : List (DenseInput M d k)) (fs : List (MvPolynomial (Fin M) k))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hfin : (zeroLocus L (generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k)))).Finite) :
    (finiteRationalDecide Q d vs).1 = true ↔ ∃ y : Fin M → k, ∀ f ∈ fs, MvPolynomial.eval y f = 0 := by
  have hpass := gate_of_finite d vs fs hv hfin
  have hall : (coordinateSteps Q d vs).all (fun s => s.1) = true :=
    (coordinateSteps_all Q d vs).mpr hpass
  rw [finiteRationalDecide_fst, hall, Bool.true_and,
    geometricFeasible_correct (L := L) _ _ _ (frobeniusSystem_valid Q d vs fs hv)]
  exact frobeniusPolys_roots (L := L) Q d hQ vs fs hv hpass

/-! ### Operation count: parameter constant times `(Nat.size Q + 1)` -/

def eliminantRowBound (M d s : ℕ) : ℕ := s * (eliminantShift M d + 1) ^ M + eliminantDegree M d

def eliminantColumns (M d : ℕ) : ℕ := (d + eliminantShift M d + 1) ^ M

def certificateBound (M d s : ℕ) : ℕ :=
  2 * eliminantRowBound M d s * eliminantColumns M d +
    (4 * eliminantColumns M d + 2 * eliminantRowBound M d s + 2) * eliminantRowBound M d s ^ 2 +
    eliminantColumns M d + eliminantRowBound M d s

def feasibilityRows (M d s : ℕ) : ℕ :=
  (s + M) * (2 * frobeniusDegree M d * 2 ^ controlledDepth M (frobeniusDegree M d) + 1) ^ M

def feasibilityColumns (M d : ℕ) : ℕ :=
  (frobeniusDegree M d + 2 * frobeniusDegree M d * 2 ^ controlledDepth M (frobeniusDegree M d) + 1) ^ M

def feasibilityBound (M d s : ℕ) : ℕ :=
  feasibilityRows M d s * feasibilityColumns M d +
    (2 * feasibilityColumns M d + 1) * feasibilityRows M d s ^ 2 + feasibilityColumns M d + 1

def coordinateFixedCost (M d s : ℕ) : ℕ :=
  certificateBound M d s + 3 * eliminantDegree M d + rowCharge M d

def coordinateSlopeCost (M d : ℕ) : ℕ := 8 * eliminantDegree M d * eliminantDegree M d

/-- The parameter-only constant `C9(M,d,s)`. -/
def decisionConstant (M d s : ℕ) : ℕ :=
  M * coordinateFixedCost M d s + M * coordinateSlopeCost M d + feasibilityBound M d s

theorem coordinateStep_cost (Q d : ℕ) (vs : List (DenseInput M d k)) (s : ℕ)
    (hs : vs.length ≤ s) (i : Fin M) :
    (coordinateStep Q d vs i).2.2 ≤ coordinateFixedCost M d s + coordinateSlopeCost M d * Nat.size Q := by
  have hn : (eliminantRows d vs i).length ≤ eliminantRowBound M d s := by
    simp only [eliminantRows, List.length_append, macaulayRows_length, lowPowerRows,
      List.length_map, List.length_range, eliminantRowBound]
    exact Nat.add_le_add_right (Nat.mul_le_mul hs (multiplierExponents_length_le _)) _
  have hcert : (eliminantCertificate d vs i).fieldOps ≤ certificateBound M d s := by
    refine (arrayCertificate_cost (eliminantRows d vs i)
      (powerRow (d + eliminantShift M d) i (eliminantDegree M d))).trans ?_
    generalize (eliminantRows d vs i).length = L at hn ⊢
    rw [boundedExponents_length]
    unfold certificateBound eliminantColumns
    gcongr
  have hres := frobeniusResidue_cost (eliminantCoefficients d vs i) Q
  have hstep : (coordinateStep Q d vs i).2.2 = (eliminantCertificate d vs i).fieldOps +
      (lowCoefficients (eliminantDegree M d) (macaulayRows d (eliminantShift M d) vs).length
        (eliminantCertificate d vs i).coefficients).2 +
      (frobeniusResidue (eliminantCoefficients d vs i) Q).2 +
      (frobeniusRowCounted (frobeniusDegree M d) (eliminantDegree M d) i
        (frobeniusResidue (eliminantCoefficients d vs i) Q).1).2 := rfl
  rw [hstep, lowCoefficients_cost, frobeniusRowCounted_cost]
  unfold coordinateFixedCost coordinateSlopeCost rowCharge
  nlinarith [hcert, hres]

theorem feasibility_cost (Q d : ℕ) (vs : List (DenseInput M d k)) (s : ℕ) (hs : vs.length ≤ s) :
    (geometricFeasible (frobeniusDegree M d) (frobeniusSystem Q d vs)).2 ≤ feasibilityBound M d s := by
  have hg := geometricFeasible_elimination_cost (frobeniusDegree M d) (frobeniusSystem Q d vs)
  dsimp only at hg
  have hlen : (frobeniusSystem Q d vs).length = vs.length + M := by
    simp [frobeniusSystem, coordinateSteps]
  have hr : (frobeniusSystem Q d vs).length * (multiplierExponents M
      (2 * frobeniusDegree M d * 2 ^ controlledDepth M (frobeniusDegree M d))).length ≤
        feasibilityRows M d s := by
    rw [hlen]
    exact Nat.mul_le_mul (by omega) (multiplierExponents_length_le _)
  refine hg.trans ?_
  unfold feasibilityBound feasibilityColumns
  gcongr

/-- Field-operation bound `C9(M,d,s) * (Nat.size Q + 1)`; only the repeated squaring sees `Q`. -/
theorem finiteRationalDecide_cost (Q d : ℕ) (vs : List (DenseInput M d k)) (s : ℕ)
    (hs : vs.length ≤ s) :
    (finiteRationalDecide Q d vs).2 ≤ decisionConstant M d s * (Nat.size Q + 1) := by
  have hops : ((coordinateSteps Q d vs).map fun t => t.2.2).sum ≤
      M * coordinateFixedCost M d s + M * coordinateSlopeCost M d * Nat.size Q := by
    have h := List.sum_le_card_nsmul ((coordinateSteps Q d vs).map fun t => t.2.2)
      (coordinateFixedCost M d s + coordinateSlopeCost M d * Nat.size Q) (by
        intro x hx
        simp only [coordinateSteps, List.map_map, List.mem_map, List.mem_finRange, true_and,
          Function.comp_apply] at hx
        obtain ⟨i, rfl⟩ := hx
        exact coordinateStep_cost Q d vs s hs i)
    simp only [coordinateSteps, List.length_map, List.length_finRange, smul_eq_mul] at h
    calc _ ≤ M * (coordinateFixedCost M d s + coordinateSlopeCost M d * Nat.size Q) := h
      _ = _ := by ring
  have hfeas := feasibility_cost Q d vs s hs
  by_cases hg : (coordinateSteps Q d vs).all (fun t => t.1) = true
  · have he : (finiteRationalDecide Q d vs).2 =
        ((coordinateSteps Q d vs).map fun t => t.2.2).sum +
          (geometricFeasible (frobeniusDegree M d) (frobeniusSystem Q d vs)).2 := by
      simp [finiteRationalDecide, frobeniusSystem, hg]
    rw [he]
    unfold decisionConstant
    nlinarith [hops, hfeas, Nat.zero_le (M * coordinateFixedCost M d s * Nat.size Q),
      Nat.zero_le (M * coordinateSlopeCost M d), Nat.zero_le (feasibilityBound M d s * Nat.size Q)]
  · have he : (finiteRationalDecide Q d vs).2 =
        ((coordinateSteps Q d vs).map fun t => t.2.2).sum := by
      simp [finiteRationalDecide, hg]
    rw [he]
    unfold decisionConstant
    nlinarith [hops, Nat.zero_le (M * coordinateFixedCost M d s * Nat.size Q),
      Nat.zero_le (M * coordinateSlopeCost M d), Nat.zero_le (feasibilityBound M d s * Nat.size Q),
      Nat.zero_le (feasibilityBound M d s)]

/-- Cost in the field size: `C9 * (Nat.size |k| + 1)` field operations. -/
theorem finiteRationalDecide_cost_card [Fintype k] (d : ℕ) (vs : List (DenseInput M d k))
    (s : ℕ) (hs : vs.length ≤ s) :
    (finiteRationalDecide (Fintype.card k) d vs).2 ≤
      decisionConstant M d s * (Nat.size (Fintype.card k) + 1) :=
  finiteRationalDecide_cost (Fintype.card k) d vs s hs

end Mathproof.Problem18FiniteParameterDecision20261001
end

-- Module 802/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPMulX20261001
section
/-!
# Multiplication by `X` modulo a monic polynomial

`mulXCom M q j C W O D T` writes, for `k < D`, the slot `O + k` with
`(if k = 0 then 0 else w_{k-1}) - cs_k * w_{D-1}`, where `cs`, `w` are the slot vectors at `C`, `W`
and `T` is a temporary slot.  This is `mulX` of the finite-parameter decision, entry by entry.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPMulX20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- The source of entry `j ≥ 1`: `w_{j-1}`. -/
def prevE (W : Expr) (j : String) : Expr := .bin .sub (plus W (.var j)) (.lit 1)

def mulXBody (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) : Com :=
  .seq (mcall r q M.mul (plus C (.var j)) (plus W (.lit (D - 1))) (.lit T))
    (.seq (mcall r q M.sub (prevE W j) (.lit T) (plus O (.var j)))
      (.assign j (plus (.var j) (.lit 1))))

def mulXCom (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) : Com :=
  .seq (mcall r q M.mul C (plus W (.lit (D - 1))) (.lit T))
  (.seq (mcall r q M.sub (.lit 0) (.lit T) O)
  (.seq (.assign j (.lit 1))
    (.while (.lt (.var j) (.lit D)) (mulXBody M q j C W O D T))))

def mulXStep (M : FieldMacros F r) (C W O : Expr) : ℕ :=
  70 + C.size + 2 * W.size + O.size + M.costMul + M.costPoint

def mulXCost (M : FieldMacros F r) (C W O : Expr) (D : ℕ) : ℕ :=
  mulXStep M C W O + 2 + (4 + mulXStep M C W O) * D + 4

/-- The entry `mulX` writes. -/
def mulXEntry (g : ℕ → K) (cv wv D k : ℕ) : K :=
  (if k = 0 then 0 else g (wv + (k - 1))) - g (cv + k) * g (wv + (D - 1))

/-- **Multiplication by `X`.** -/
theorem mulX_run (M : FieldMacros F r) (q : RNames) (j : String) (hjS : j ∉ regNames r)
    (hjW : j ≠ q.WS) (l : List String) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ j)
    (C W O : Expr) (hC : VarsIn l C) (hW : VarsIn l W) (hO : VarsIn l O)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {cv wv ov D T : ℕ}
    (hcv : C.evalB B σ = some cv) (hwv : W.evalB B σ = some wv) (hov : O.evalB B σ = some ov)
    (hD : 1 ≤ D) (hz : val F r q.WS σ 0 = 0) (hT0 : T ≠ 0) (hTS : T < Sn)
    (hcS : cv + D ≤ Sn) (hwS : wv + D ≤ Sn) (hoS : ov + D ≤ Sn) (ho1 : 1 ≤ ov)
    (hTc : T < cv ∨ cv + D ≤ T) (hTw : T < wv ∨ wv + D ≤ T) (hTo : T < ov ∨ ov + D ≤ T)
    (hoc : ov + D ≤ cv ∨ cv + D ≤ ov) (how : ov + D ≤ wv ∨ wv + D ≤ ov) :
    ∃ τ, Run B (mulXCom M q j C W O D T) σ τ (mulXCost M C W O D) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < D, val F r q.WS τ (ov + k) = mulXEntry (val F r q.WS σ) cv wv D k) ∧
      (∀ s < Sn, s ≠ T → (s < ov ∨ ov + D ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ j → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hjA : j ≠ r.aBase := fun h => hjS (h ▸ by simp [regNames, scalarNames])
  have hjB : j ≠ r.bBase := fun h => hjS (h ▸ by simp [regNames, scalarNames])
  have toL : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ j → τ.vars x = σ.vars x) →
      ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx => h x (hl x hx).1 (hl x hx).2
  have hWl : (plus W (.lit (D - 1))).evalB B σ = some (wv + (D - 1)) := by
    unfold plus; exact evalB_bin hwv (evalB_lit (by omega)) (by change wv + (D - 1) < B; omega)
  -- entry 0
  obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.mul_spec hS C (plus W (.lit (D - 1))) (.lit T)
    hcv hWl (evalB_lit (by omega)) ⟨hlA W hW, trivial⟩ trivial trivial (by omega) (by omega) hTS
    (by omega) (by omega)
  have hreg1 : ∀ x, x ∉ regNames r → τ1.vars x = σ.vars x := call_regs_all hc1
  have hov1 : O.evalB B τ1 = some ov := by
    rw [evalB_congr_varsIn (fun x hx => hreg1 x (hl x hx).1) O hO]; exact hov
  obtain ⟨τ2, hr2, hv2, hc2⟩ := slot_call F r M.sub_spec hc1.slots (.lit 0) (.lit T) O
    (evalB_lit (by omega)) (evalB_lit (by omega)) hov1 trivial (hlA O hO) (hlB O hO)
    (by omega) hTS (by omega) (by omega) (by omega)
  have hreg2 : ∀ x, x ∉ regNames r → τ2.vars x = σ.vars x := fun x hx => by
    rw [call_regs_all hc2 x hx, hreg1 x hx]
  -- values after entry 0
  have hT1 : val F r q.WS τ1 T = val F r q.WS σ cv * val F r q.WS σ (wv + (D - 1)) := hv1
  have hfr2 : ∀ s < Sn, s ≠ T → s ≠ ov → val F r q.WS τ2 s = val F r q.WS σ s := by
    intro s hs h1 h2
    rw [call_val hc2 hs h2, call_val hc1 hs h1]
  have hv0 : val F r q.WS τ2 (ov + 0) = mulXEntry (val F r q.WS σ) cv wv D 0 := by
    rw [Nat.add_zero, hv2, call_val hc1 (s := 0) (by omega) (by omega), hz, hT1]
    simp [mulXEntry]
  -- the loop
  set τ3 := τ2.setVar j 1 with hτ3
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ 1 ≤ τ.vars j ∧ τ.vars j ≤ D ∧
    (∀ x, x ∉ regNames r → x ≠ j → τ.vars x = σ.vars x) ∧
    (∀ k < τ.vars j, val F r q.WS τ (ov + k) = mulXEntry (val F r q.WS σ) cv wv D k) ∧
    (∀ s < Sn, s ≠ T → (s < ov ∨ ov + τ.vars j ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI3 : I τ3 := by
    refine ⟨Slots.setVar F r hc2.slots hjS hjW 1, by simp [hτ3], by simp [hτ3]; omega, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro x hx hxj
      simp only [hτ3, vars_setVar, if_neg hxj]; exact hreg2 x hx
    · intro k hk
      simp only [hτ3, vars_setVar, if_true] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hτ3, val_setVar F r hjW]; exact hv0
    · intro s hs h1 h2
      simp only [hτ3, vars_setVar, if_true] at h2
      rw [hτ3, val_setVar F r hjW]
      exact hfr2 s hs h1 (by omega)
    · intro a h1 h2
      simp only [hτ3, arrs_setVar]
      rw [hc2.arrays a h1 h2, hc1.arrays a h1 h2]
    · simp only [hτ3, inp_setVar]; rw [hc2.inp, hc1.inp]
    · simp only [hτ3, out_setVar]; rw [hc2.out, hc1.out]
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var j) (.lit D)).evalB B τ = some b := by
    intro τ hτ
    exact ⟨_, evalB_condLt (evalB_var (by have := hτ.2.2.1; omega)) (evalB_lit (by omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var j) (.lit D)).evalB B τ = some true →
      ∃ τ', Run B (mulXBody M q j C W O D T) τ τ' (mulXStep M C W O) ∧ I τ' ∧
        D - τ'.vars j < D - τ.vars j := by
    intro τ hτ hc
    obtain ⟨hSτ, hj1, hjD, hregs, hdone, hrest, harr, hinp, hout⟩ := hτ
    obtain ⟨jv, hjv⟩ : ∃ jv, τ.vars j = jv := ⟨_, rfl⟩
    rw [hjv] at hj1 hjD hdone hrest
    have hjlt : jv < D := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_lit (by omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hjv] at hc; exact hc
    have hcτ : C.evalB B τ = some cv := by
      rw [evalB_congr_varsIn (toL τ hregs) C hC]; exact hcv
    have hwτ : W.evalB B τ = some wv := by
      rw [evalB_congr_varsIn (toL τ hregs) W hW]; exact hwv
    have hoτ : O.evalB B τ = some ov := by
      rw [evalB_congr_varsIn (toL τ hregs) O hO]; exact hov
    have hjvar : (Expr.var j).evalB B τ = some jv := by
      rw [← hjv]; exact evalB_var (by rw [hjv]; omega)
    have hCj : (plus C (.var j)).evalB B τ = some (cv + jv) := by
      unfold plus; exact evalB_bin hcτ hjvar (by change cv + jv < B; omega)
    have hWl' : (plus W (.lit (D - 1))).evalB B τ = some (wv + (D - 1)) := by
      unfold plus; exact evalB_bin hwτ (evalB_lit (by omega)) (by change wv + (D - 1) < B; omega)
    obtain ⟨τa, hra, hva, hca⟩ := slot_call F r M.mul_spec hSτ (plus C (.var j))
      (plus W (.lit (D - 1))) (.lit T) hCj hWl' (evalB_lit (by omega))
      ⟨hlA W hW, trivial⟩ trivial trivial (by omega) (by omega) hTS (by omega) (by omega)
    have hrega : ∀ x, x ∉ regNames r → τa.vars x = τ.vars x := call_regs_all hca
    have hja : τa.vars j = jv := by rw [hrega j hjS, hjv]
    have hjvar' : (Expr.var j).evalB B τa = some jv := by
      rw [← hja]; exact evalB_var (by rw [hja]; omega)
    have hwa : W.evalB B τa = some wv := by
      rw [evalB_congr_varsIn (fun x hx => hrega x (hl x hx).1) W hW]; exact hwτ
    have hoa : O.evalB B τa = some ov := by
      rw [evalB_congr_varsIn (fun x hx => hrega x (hl x hx).1) O hO]; exact hoτ
    have hprev : (prevE W j).evalB B τa = some (wv + (jv - 1)) := by
      unfold prevE plus
      have h1 : (Expr.bin .add W (.var j)).evalB B τa = some (wv + jv) :=
        evalB_bin hwa hjvar' (by change wv + jv < B; omega)
      have h2 := evalB_bin (op := .sub) h1 (evalB_lit (σ := τa) (B := B) (n := 1) (by omega))
        (by change wv + jv - 1 < B; omega)
      rw [show wv + (jv - 1) = wv + jv - 1 by omega]
      exact h2
    have hOj : (plus O (.var j)).evalB B τa = some (ov + jv) := by
      unfold plus; exact evalB_bin hoa hjvar' (by change ov + jv < B; omega)
    obtain ⟨τb, hrb, hvb, hcb⟩ := slot_call F r M.sub_spec hca.slots (prevE W j) (.lit T)
      (plus O (.var j)) hprev (evalB_lit (by omega)) hOj
      trivial ⟨hlA O hO, hjA⟩ ⟨hlB O hO, hjB⟩ (by omega) hTS (by omega)
      (by omega) (by omega)
    have hregb : ∀ x, x ∉ regNames r → τb.vars x = τa.vars x := call_regs_all hcb
    have hjb : τb.vars j = jv := by rw [hregb j hjS, hja]
    have hinc : (plus (.var j) (.lit 1)).evalB B τb = some (jv + 1) := by
      unfold plus
      rw [← hjb]
      exact evalB_bin (evalB_var (by rw [hjb]; omega)) (evalB_lit (by omega))
        (by change τb.vars j + 1 < B; rw [hjb]; omega)
    -- the new entry
    have hTa : val F r q.WS τa T =
        val F r q.WS σ (cv + jv) * val F r q.WS σ (wv + (D - 1)) := by
      rw [hva, hrest (cv + jv) (by omega) (by omega) (by omega),
        hrest (wv + (D - 1)) (by omega) (by omega) (by omega)]
    have hnew : val F r q.WS τb (ov + jv) = mulXEntry (val F r q.WS σ) cv wv D jv := by
      rw [hvb, hTa, call_val hca (s := wv + (jv - 1)) (by omega) (by omega),
        hrest (wv + (jv - 1)) (by omega) (by omega) (by omega)]
      simp only [mulXEntry, if_neg (by omega : jv ≠ 0)]
    refine ⟨τb.setVar j (jv + 1), ?_, ⟨Slots.setVar F r hcb.slots hjS hjW _, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · refine (hra.seq (hrb.seq (Run.assign hinc))).mono ?_
      unfold mulXStep
      simp only [plus, prevE, Expr.size]
      omega
    · simp
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxj
      simp only [vars_setVar, if_neg hxj]
      rw [hregb x hx, hrega x hx]; exact hregs x hx hxj
    · intro k hk
      simp only [vars_setVar, if_true] at hk
      rw [val_setVar F r hjW]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · rw [call_val hcb (s := ov + k) (by omega) (by omega),
          call_val hca (s := ov + k) (by omega) (by omega)]
        exact hdone k hk
      · rw [hk]; exact hnew
    · intro s hs h1 h2
      simp only [vars_setVar, if_true] at h2
      rw [val_setVar F r hjW, call_val hcb hs (by omega), call_val hca hs h1]
      exact hrest s hs h1 (by omega)
    · intro a h1 h2
      simp only [arrs_setVar]; rw [hcb.arrays a h1 h2, hca.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hcb.inp, hca.inp]; exact hinp
    · simp only [out_setVar]; rw [hcb.out, hca.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => D - τ.vars j) (mulXStep M C W O)
    hdef hstep hI3
  obtain ⟨hSw, hj1, hjD, hregs, hdone, hrest, harr, hinp, hout⟩ := hIw
  have hjeq : τw.vars j = D := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_lit (by omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    omega
  rw [hjeq] at hdone hrest
  refine ⟨τw, ?_, hSw, hdone, fun s hs h1 h2 => hrest s hs h1 h2, hregs, harr, hinp, hout⟩
  have h3 : Run B (.assign j (.lit 1)) τ2 τ3 2 := Run.assign (evalB_lit (by omega))
  refine (hr1.seq (hr2.seq (h3.seq hrw))).mono ?_
  simp only [hτ3, vars_setVar, if_true]
  have e2 : (Cond.lt (Expr.var j) (Expr.lit D)).size = 3 := rfl
  rw [e2, show (1 : ℕ) + 3 = 4 from rfl]
  have hm : (4 + mulXStep M C W O) * (D - 1) ≤ (4 + mulXStep M C W O) * D :=
    Nat.mul_le_mul_left _ (by omega)
  have hX : mulXStep M C W O = 70 + C.size + 2 * W.size + O.size + M.costMul + M.costPoint := rfl
  unfold mulXCost
  simp only [plus, Expr.size]
  omega

end Mathproof.Problem18ClaudeIMPMulX20261001
end

-- Module 803/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPAxpyL20261001
section
/-!
# Row updates over arbitrary address registers

`axpyL_run` is `axpy_run` with the address expressions over any register list avoiding the
field-macro registers and the counter.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPAxpyL20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- **The row update over arbitrary address registers.** -/
theorem axpyL_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j) (D S : Expr)
    (hDp : VarsIn l D) (hSp : VarsIn l S)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    {dv sv Nv : ℕ} (hDv : D.evalB B σ = some dv) (hSv : S.evalB B σ = some sv)
    (hN : σ.vars q.N = Nv) (hdfit : dv + Nv ≤ Sn) (hsfit : sv + Nv ≤ Sn) (hd5 : 5 ≤ dv)
    (hs5 : 5 ≤ sv) (hds : dv + Nv ≤ sv ∨ sv + Nv ≤ dv) :
    ∃ τ, Run B (axpyLoop M q D S) σ τ (axpyCost M D S Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < Nv, val F r q.WS τ (dv + k) =
        val F r q.WS σ (dv + k) - val F r q.WS σ 2 * val F r q.WS σ (sv + k)) ∧
      (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → s ≠ 3 → s ≠ 4 → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧ τ.vars q.j = Nv ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hnoA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hnoB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hjA : q.j ≠ r.aBase := (hq.reg_ok q.j_mem).2.1
  have hjB : q.j ≠ r.bBase := (hq.reg_ok q.j_mem).2.2.1
  have hjS : q.j ∉ regNames r := hq.2 _ q.j_mem
  have hjW : q.j ≠ q.WS := fun h => hq.WS_ne_j h.symm
  have hNB : Nv < B := by omega
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have toFix : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) →
      ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx =>
    h x (hl x hx).1 (hl x hx).2
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.j ≤ Nv ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧
    (∀ k < Nv, val F r q.WS τ (dv + k) = if k < τ.vars q.j then
        val F r q.WS σ (dv + k) - val F r q.WS σ 2 * val F r q.WS σ (sv + k)
      else val F r q.WS σ (dv + k)) ∧
    (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → s ≠ 3 → s ≠ 4 → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar q.j 0) := by
    refine ⟨Slots.setVar F r hS hjS hjW 0, by simp, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro x _ hxj
      simp only [vars_setVar, if_neg hxj]
    · intro k _
      simp only [vars_setVar, if_true, Nat.not_lt_zero, if_false]
      exact val_setVar F r hjW σ 0 _
    · intro s _ _ _ _; exact val_setVar F r hjW σ 0 s
    · intro a _ _; rfl
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some v := by
    intro τ hτ
    have hNτ : τ.vars q.N = Nv := by rw [hτ.2.2.1 q.N hNS hNj, hN]
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hNτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (axpyBody M q D S) τ τ' (axpyStep M D S) ∧ I τ' ∧
        Nv - τ'.vars q.j < Nv - τ.vars q.j := by
    intro τ hτ hc
    obtain ⟨hSτ, hjle, hfix, hdst, hfr, harr, hinp, hout⟩ := hτ
    have hNτ : τ.vars q.N = Nv := by rw [hfix q.N hNS hNj, hN]
    have hkN : τ.vars q.j < Nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNτ]; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hNτ] at hc; exact hc
    have hDτ : D.evalB B τ = some dv := by
      rw [evalB_congr_varsIn (toFix τ hfix) D hDp]; exact hDv
    have hSτv : S.evalB B τ = some sv := by
      rw [evalB_congr_varsIn (toFix τ hfix) S hSp]; exact hSv
    have hsrc : sv + τ.vars q.j < dv ∨ dv + Nv ≤ sv + τ.vars q.j := by omega
    -- multiply
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.mul_spec hSτ (.lit 2) (plus S (.var q.j))
      (.lit 3) (evalB_lit (by omega)) (evalB_plus_var hSτv rfl (by omega)) (evalB_lit (by omega))
      ⟨hnoA S hSp, hjA⟩ trivial trivial (by omega) (by omega) (by omega) (by omega) (by omega)
    have hfix1 : ∀ x ∈ q.list, τ1.vars x = τ.vars x := call_regs hq hc1
    have hD1 : D.evalB B τ1 = some dv := by
      rw [evalB_congr_varsIn (fun x hx => call_regs_all hc1 x (hl x hx).1) D hDp]; exact hDτ
    -- subtract
    obtain ⟨τ2, hr2, hv2, hc2⟩ := slot_call F r M.sub_spec hc1.slots (plus D (.var q.j))
      (.lit 3) (.lit 4) (evalB_plus_var hD1 (hfix1 q.j q.j_mem) (by omega)) (evalB_lit (by omega))
      (evalB_lit (by omega)) trivial trivial trivial (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hfix2 : ∀ x ∈ q.list, τ2.vars x = τ1.vars x := call_regs hq hc2
    have hD2 : D.evalB B τ2 = some dv := by
      rw [evalB_congr_varsIn (fun x hx => (call_regs_all hc2 x (hl x hx).1).trans
        (call_regs_all hc1 x (hl x hx).1)) D hDp]
      exact hDτ
    -- store back
    obtain ⟨τ3, hr3, hv3, hc3⟩ := slot_call F r M.copy_spec hc2.slots (.lit 4) (.lit 4)
      (plus D (.var q.j)) (evalB_lit (by omega)) (evalB_lit (by omega))
      (evalB_plus_var hD2 ((hfix2 q.j q.j_mem).trans (hfix1 q.j q.j_mem)) (by omega))
      trivial ⟨hnoA D hDp, hjA⟩ ⟨hnoB D hDp, hjB⟩ (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hfix3 : ∀ x ∈ q.list, τ3.vars x = τ2.vars x := call_regs hq hc3
    have hj3 : τ3.vars q.j = τ.vars q.j := by
      rw [hfix3 _ q.j_mem, hfix2 _ q.j_mem, hfix1 _ q.j_mem]
    have hinc : (plus (.var q.j) (.lit 1)).evalB B τ3 = some (τ.vars q.j + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hj3]; exact evalB_var (by rw [hj3]; omega)) (evalB_lit (by omega))
        (by change τ.vars q.j + 1 < B; omega)
    have hr4 := Run.assign (x := q.j) hinc
    refine ⟨τ3.setVar q.j (τ.vars q.j + 1), ?_, ⟨Slots.setVar F r hc3.slots hjS hjW _, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (hr2.seq (hr3.seq hr4))).mono ?_
      have e1 : (plus S (Expr.var q.j)).size = S.size + 2 := rfl
      have e2 : (plus D (Expr.var q.j)).size = D.size + 2 := rfl
      have e3 : (plus (Expr.var q.j) (Expr.lit 1)).size = 3 := rfl
      have e4 : (Expr.lit 2).size = 1 := rfl
      have e5 : (Expr.lit 3).size = 1 := rfl
      have e6 : (Expr.lit 4).size = 1 := rfl
      rw [e1, e2, e3, e4, e5, e6]
      unfold axpyStep
      omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxj
      simp only [vars_setVar, if_neg hxj]
      rw [call_regs_all hc3 x hx, call_regs_all hc2 x hx, call_regs_all hc1 x hx]
      exact hfix x hx hxj
    · intro m hm
      rw [val_setVar F r hjW]
      simp only [vars_setVar, if_true]
      by_cases hmk : m = τ.vars q.j
      · rw [hmk, if_pos (Nat.lt_succ_self _), hv3, hv2, hv1,
          call_val hc1 (by omega) (by omega : dv + τ.vars q.j ≠ 3), hdst _ hkN,
          if_neg (lt_irrefl _), hfr 2 (by omega) (Or.inl (by omega)) (by decide) (by decide),
          hfr _ (by omega) hsrc (by omega) (by omega)]
      · rw [call_val hc3 (by omega) (by omega : dv + m ≠ dv + τ.vars q.j),
          call_val hc2 (by omega) (by omega : dv + m ≠ 4),
          call_val hc1 (by omega) (by omega : dv + m ≠ 3), hdst m hm]
        by_cases hlt : m < τ.vars q.j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro s hs hout' h3 h4
      have hsk : s ≠ dv + τ.vars q.j := by omega
      rw [val_setVar F r hjW, call_val hc3 hs hsk, call_val hc2 hs h4, call_val hc1 hs h3]
      exact hfr s hs hout' h3 h4
    · intro a h1 h2
      simp only [arrs_setVar]
      rw [hc3.arrays a h1 h2, hc2.arrays a h1 h2, hc1.arrays a h1 h2]
      exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc3.inp, hc2.inp, hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc3.out, hc2.out, hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars q.j) (axpyStep M D S)
    hdef hstep hI0
  obtain ⟨hSf, hjf, hfixf, hdstf, hfrf, harrf, hinpf, houtf⟩ := hIf
  have hNf : τf.vars q.N = Nv := by rw [hfixf q.N hNS hNj, hN]
  have hjeq : τf.vars q.j = Nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hNf] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, hfrf, ?_, hjeq, harrf, hinpf, houtf⟩
  · have h0 : (Expr.lit 0).evalB B σ = some 0 := evalB_lit (by omega)
    refine ((Run.assign (x := q.j) h0).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.j) (Expr.var q.N)).size = 3 := rfl
    rw [e1, e2]
    unfold axpyCost
    ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]
  · exact hfixf

end Mathproof.Problem18ClaudeIMPAxpyL20261001
end

-- Module 804/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPResidue20261001
section
/-!
# Residue multiplication as a program

`mulModCom` computes `(mulMod cs p q).1`: the accumulator `A` starts at zero, `X1` at `p`, and for
`j < D` it adds `q_j · X1` to `A` and replaces `X1` by `X · X1 mod m` (via `X2`).  This is the loop
`mulLoop` of the finite-parameter decision, step by step.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Mathproof.Problem18ClaudeIMPResidue20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPAxpyL20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPMulX20261001
open Mathproof.Problem18FiniteParameterDecision20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-- The slots `base, …, base + D - 1` hold the vector `v`. -/
def SlotVec (g : ℕ → K) (base : ℕ) {D : ℕ} (v : Vector K D) : Prop :=
  ∀ k (hk : k < D), g (base + k) = v[k]

theorem vget_eq {D : ℕ} (v : Vector K D) {k : ℕ} (hk : k < D) : vget v k = v[k] := by
  simp [vget, hk]

theorem mulX_entry {D : ℕ} (hD : 1 ≤ D) (g : ℕ → K) {cv wv : ℕ} (cs w : Vector K D)
    (hc : SlotVec g cv cs) (hw : SlotVec g wv w) (k : ℕ) (hk : k < D) :
    mulXEntry g cv wv D k = (mulX cs w).1[k] := by
  have hD1 : D - 1 < D := by omega
  simp only [mulX, countedOfFn_fst, Vector.getElem_ofFn, mulXEntry, Fin.val_mk]
  rw [hc k hk, hw (D - 1) hD1, vget_eq cs hk, vget_eq w hD1]
  by_cases h0 : k = 0
  · subst h0; simp
  · have hk1 : k - 1 < D := by omega
    rw [if_neg h0, if_neg h0, hw (k - 1) hk1, vget_eq w hk1]

theorem mulLoop_succ_fst {D : ℕ} (cs p q : Vector K D) (j : ℕ) (k : ℕ) (hk : k < D) :
    (mulLoop cs p q (j + 1)).1[k] =
      (mulLoop cs p q j).1[k] + vget q j * (mulLoop cs p q j).2.1[k] := by
  simp only [mulLoop, countedOfFn_fst, Vector.getElem_ofFn]
  rw [vget_eq _ hk, vget_eq _ hk]

theorem mulLoop_succ_snd {D : ℕ} (cs p q : Vector K D) (j : ℕ) :
    (mulLoop cs p q (j + 1)).2.1 = (mulX cs (mulLoop cs p q j).2.1).1 := by
  simp only [mulLoop]

theorem mulLoop_zero_fst {D : ℕ} (cs p q : Vector K D) (k : ℕ) (hk : k < D) :
    (mulLoop cs p q 0).1[k] = 0 := by
  simp [mulLoop]

theorem mulLoop_zero_snd {D : ℕ} (cs p q : Vector K D) : (mulLoop cs p q 0).2.1 = p := by
  simp [mulLoop]

/-! ### The program -/

def mulModBody (M : FieldMacros F r) (q : RNames) (mj xj : String) (C Qe A X1 X2 : Expr)
    (D : ℕ) : Com :=
  .seq (mcall r q M.neg (plus Qe (.var mj)) (plus Qe (.var mj)) (.lit 2))
  (.seq (axpyLoop M q A X1)
  (.seq (mulXCom M q xj C X1 X2 D 1)
  (.seq (copyLoop M q X1 X2)
    (.assign mj (plus (.var mj) (.lit 1))))))

/-- `A := (mulMod cs p q).1`. -/
def mulModCom (M : FieldMacros F r) (q : RNames) (mj xj : String) (C P Qe A X1 X2 : Expr)
    (D : ℕ) : Com :=
  .seq (gatherCom M q (.lit 0) A (List.replicate D none) 0)
  (.seq (.assign q.N (.lit D))
  (.seq (copyLoop M q X1 P)
  (.seq (.assign mj (.lit 0))
    (.while (.lt (.var mj) (.lit D)) (mulModBody M q mj xj C Qe A X1 X2 D)))))

def mulModStep (M : FieldMacros F r) (C Qe A X1 X2 : Expr) (D : ℕ) : ℕ :=
  (15 + 2 * (Qe.size + 2) + 1 + M.costPoint) + (axpyCost M A X1 D +
    (mulXCost M C X1 X2 D + (copyCost M X1 X2 D + 4)))

def mulModCost (M : FieldMacros F r) (C P Qe A X1 X2 : Expr) (D : ℕ) : ℕ :=
  gatherCost M (.lit 0) A D + (2 + (copyCost M X1 P D + (2 + ((4 + mulModStep M C Qe A X1 X2 D) * D + 4))))

/-- Disjointness of two slot intervals of length `D`. -/
def Apart (a b D : ℕ) : Prop := a + D ≤ b ∨ b + D ≤ a

/-- **Residue multiplication.** -/
theorem mulMod_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (mj xj : String)
    (hmS : mj ∉ regNames r) (hxS : xj ∉ regNames r) (hmW : mj ≠ q.WS) (hxW : xj ≠ q.WS)
    (hmx : mj ≠ xj) (hmJ : mj ≠ q.j) (hxJ : xj ≠ q.j) (hmN : mj ≠ q.N) (hxN : xj ≠ q.N)
    (l : List String) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j ∧ x ≠ mj ∧ x ≠ xj ∧ x ≠ q.N)
    (C P Qe A X1 X2 : Expr) (hC : VarsIn l C) (hP : VarsIn l P) (hQ : VarsIn l Qe)
    (hA : VarsIn l A) (hX1 : VarsIn l X1) (hX2 : VarsIn l X2)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {cv pv qv av x1 x2 D : ℕ}
    (ecv : C.evalB B σ = some cv) (epv : P.evalB B σ = some pv) (eqv : Qe.evalB B σ = some qv)
    (eav : A.evalB B σ = some av) (ex1 : X1.evalB B σ = some x1) (ex2 : X2.evalB B σ = some x2)
    (hD : 1 ≤ D) (hz : val F r q.WS σ 0 = 0)
    (h5 : 5 ≤ cv ∧ 5 ≤ pv ∧ 5 ≤ qv ∧ 5 ≤ av ∧ 5 ≤ x1 ∧ 5 ≤ x2)
    (hfit : cv + D ≤ Sn ∧ pv + D ≤ Sn ∧ qv + D ≤ Sn ∧ av + D ≤ Sn ∧ x1 + D ≤ Sn ∧ x2 + D ≤ Sn)
    (hord : cv + D ≤ av ∧ pv + D ≤ av ∧ qv + D ≤ av ∧ av + D ≤ x1 ∧ x1 + D ≤ x2)
    (cs p qq : Vector K D) (hcs : SlotVec (val F r q.WS σ) cv cs)
    (hp : SlotVec (val F r q.WS σ) pv p) (hqq : SlotVec (val F r q.WS σ) qv qq) :
    ∃ τ, Run B (mulModCom M q mj xj C P Qe A X1 X2 D) σ τ (mulModCost M C P Qe A X1 X2 D) ∧
      Slots F r q.WS Sn B τ ∧ SlotVec (val F r q.WS τ) av (mulMod cs p qq).1 ∧
      (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < av ∨ av + D ≤ s) →
        (s < x1 ∨ x1 + D ≤ s) → (s < x2 ∨ x2 + D ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ≠ mj → x ≠ xj → τ.vars x = σ.vars x) ∧
      τ.vars q.N = D ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  obtain ⟨c5, p5, q5, a5, x15, x25⟩ := h5
  obtain ⟨cS, pS, qS, aS, x1S, x2S⟩ := hfit
  obtain ⟨oca, opa, oqa, oax1, ox12⟩ := hord
  have hSB := hS.slots_word
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hjS : q.j ∉ regNames r := hq.2 _ q.j_mem
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hmA : mj ≠ r.aBase := fun h => hmS (h ▸ by simp [regNames, scalarNames])
  have hlc : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j := fun x hx => ⟨(hl x hx).1, (hl x hx).2.1⟩
  have hlx : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ xj :=
    fun x hx => ⟨(hl x hx).1, (hl x hx).2.2.2.1⟩
  -- the stable registers
  let Stab : Env → Prop := fun τ =>
    ∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ≠ mj → x ≠ xj → τ.vars x = σ.vars x
  have stl : ∀ τ, Stab τ → ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx =>
    h x (hl x hx).1 (hl x hx).2.1 (hl x hx).2.2.2.2 (hl x hx).2.2.1 (hl x hx).2.2.2.1
  have ev : ∀ τ, Stab τ → ∀ (e : Expr) (v : ℕ), VarsIn l e → e.evalB B σ = some v →
      e.evalB B τ = some v := fun τ h e v he hv => by
    rw [evalB_congr_varsIn (stl τ h) e he]; exact hv
  -- initial zero accumulator
  obtain ⟨τa, hra, hSa, hva, hfra, hrega, harra, hinpa, houta⟩ :=
    gather_run M q l (fun x hx => (hl x hx).1) (.lit 0) A trivial hA (List.replicate D none) 0 σ hS
      (evalB_lit (by omega)) eav hz (by omega) (by simp; omega) (by simp)
  simp only [List.length_replicate, Nat.add_zero] at hva hfra
  have sta : Stab τa := fun x hx _ _ _ _ => hrega x hx
  -- q.N := D, X1 := p
  set τb := τa.setVar q.N D with hτb
  have hSb : Slots F r q.WS Sn B τb := Slots.setVar F r hSa hNS hNW D
  have stb : Stab τb := fun x hx h1 h2 h3 h4 => by
    simp only [hτb, vars_setVar, if_neg h2]; exact sta x hx h1 h2 h3 h4
  obtain ⟨τc, hrc, hSc, hvc, hfrc, hregc, hjc, harrc, hinpc, houtc⟩ :=
    copy_run M q hq l hlc X1 P hX1 hP hSb (ev τb stb X1 x1 hX1 ex1) (ev τb stb P pv hP epv)
      (show τb.vars q.N = D by simp [hτb]) (by omega) (by omega) (Or.inr (by omega))
  have stc : Stab τc := fun x hx h1 h2 h3 h4 => by rw [hregc x hx h1]; exact stb x hx h1 h2 h3 h4
  have hNc : τc.vars q.N = D := by
    rw [hregc q.N hNS (hq.ne_of (by intro h; simp [RNames.list, h]))]; simp [hτb]
  have hvb : ∀ s, val F r q.WS τb s = val F r q.WS τa s := fun s => val_setVar F r hNW τa D s
  set τd := τc.setVar mj 0 with hτd
  have hvd : ∀ s, val F r q.WS τd s = val F r q.WS τc s := fun s => val_setVar F r hmW τc 0 s
  -- the frame predicate
  let Out : ℕ → Prop := fun s => s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 4 ∧ (s < av ∨ av + D ≤ s) ∧
    (s < x1 ∨ x1 + D ≤ s) ∧ (s < x2 ∨ x2 + D ≤ s)
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars mj ≤ D ∧ Stab τ ∧ τ.vars q.N = D ∧
    SlotVec (val F r q.WS τ) av (mulLoop cs p qq (τ.vars mj)).1 ∧
    SlotVec (val F r q.WS τ) x1 (mulLoop cs p qq (τ.vars mj)).2.1 ∧
    (∀ s < Sn, Out s → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hId : I τd := by
    refine ⟨Slots.setVar F r hSc hmS hmW 0, by simp [hτd], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx h1 h2 h3 h4
      simp only [hτd, vars_setVar, if_neg h3]; exact stc x hx h1 h2 h3 h4
    · simp only [hτd, vars_setVar, if_neg hmN.symm]; exact hNc
    · intro k hk
      simp only [hτd, vars_setVar, if_true]
      rw [hvd, hfrc (av + k) (by omega) (by omega), hvb, hva k hk, mulLoop_zero_fst cs p qq k hk]
      simp [gval]
    · intro k hk
      simp only [hτd, vars_setVar, if_true]
      rw [hvd, hvc k hk, hvb, hfra (pv + k) (by omega) (by omega), hp k hk]
      simp only [mulLoop_zero_snd]
    · intro s hs ho
      obtain ⟨o1, o2, o3, o4, oa, ox1, ox2⟩ := ho
      rw [hvd, hfrc s hs ox1, hvb, hfra s hs oa]
    · intro a h1 h2
      simp only [hτd, arrs_setVar]; rw [harrc a h1 h2, hτb, arrs_setVar, harra a h1 h2]
    · simp only [hτd, inp_setVar]; rw [hinpc, hτb, inp_setVar, hinpa]
    · simp only [hτd, out_setVar]; rw [houtc, hτb, out_setVar, houta]
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var mj) (.lit D)).evalB B τ = some b := by
    intro τ hτ
    exact ⟨_, evalB_condLt (evalB_var (by have := hτ.2.1; omega)) (evalB_lit (by omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var mj) (.lit D)).evalB B τ = some true →
      ∃ τ', Run B (mulModBody M q mj xj C Qe A X1 X2 D) τ τ' (mulModStep M C Qe A X1 X2 D) ∧
        I τ' ∧ D - τ'.vars mj < D - τ.vars mj := by
    intro τ hτ hcnd
    obtain ⟨hSτ, hle, hst, hNτ, hacc, hxp, hfr, harr, hinp, hout⟩ := hτ
    obtain ⟨jv, hjv⟩ : ∃ jv, τ.vars mj = jv := ⟨_, rfl⟩
    rw [hjv] at hle hacc hxp
    have hjlt : jv < D := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_lit (by omega))] at hcnd
      simp only [Option.some.injEq, decide_eq_true_eq] at hcnd
      rw [hjv] at hcnd; exact hcnd
    -- slot 2 := -q_j
    have eQj : (plus Qe (.var mj)).evalB B τ = some (qv + jv) :=
      evalB_plus_var (ev τ hst Qe qv hQ eqv) hjv (by omega)
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.neg_spec hSτ (plus Qe (.var mj))
      (plus Qe (.var mj)) (.lit 2) eQj eQj (evalB_lit (by omega)) ⟨hlA Qe hQ, hmA⟩ trivial
      trivial (by omega) (by omega) (by omega) (by omega) (by omega)
    have hreg1 : ∀ x, x ∉ regNames r → τ1.vars x = τ.vars x := call_regs_all hc1
    have st1 : Stab τ1 := fun x hx h1 h2 h3 h4 => by rw [hreg1 x hx]; exact hst x hx h1 h2 h3 h4
    have hN1 : τ1.vars q.N = D := by rw [hreg1 q.N hNS, hNτ]
    have hq2 : val F r q.WS τ1 2 = -qq[jv] := by
      rw [hv1, hfr (qv + jv) (by omega) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega),
        hqq jv hjlt]
    -- A := A + q_j X1
    obtain ⟨τ2, hr2, hS2, hv2, hfr2, hreg2, hj2, harr2, hinp2, hout2⟩ :=
      axpyL_run M q hq l hlc A X1 hA hX1 hc1.slots (ev τ1 st1 A av hA eav)
        (ev τ1 st1 X1 x1 hX1 ex1) hN1 (by omega) (by omega) (by omega) (by omega) (Or.inl oax1)
    have st2 : Stab τ2 := fun x hx h1 h2 h3 h4 => by rw [hreg2 x hx h1]; exact st1 x hx h1 h2 h3 h4
    have hN2 : τ2.vars q.N = D := by
      rw [hreg2 q.N hNS (hq.ne_of (by intro h; simp [RNames.list, h])), hN1]
    have hz2 : val F r q.WS τ2 0 = 0 := by
      rw [hfr2 0 (by omega) (Or.inl (by omega)) (by omega) (by omega),
        call_val hc1 (s := 0) (by omega) (by omega),
        hfr 0 (by omega) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)]
      exact hz
    have hcs2 : SlotVec (val F r q.WS τ2) cv cs := by
      intro k hk
      rw [hfr2 (cv + k) (by omega) (by omega) (by omega) (by omega),
        call_val hc1 (s := cv + k) (by omega) (by omega),
        hfr (cv + k) (by omega) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)]
      exact hcs k hk
    have hxp2 : SlotVec (val F r q.WS τ2) x1 (mulLoop cs p qq jv).2.1 := by
      intro k hk
      rw [hfr2 (x1 + k) (by omega) (by omega) (by omega) (by omega),
        call_val hc1 (s := x1 + k) (by omega) (by omega)]
      exact hxp k hk
    -- X2 := X · X1
    obtain ⟨τ3, hr3, hS3, hv3, hfr3, hreg3, harr3, hinp3, hout3⟩ :=
      mulX_run (D := D) (T := 1) M q xj hxS hxW l hlx C X1 X2 hC hX1 hX2 hS2 (ev τ2 st2 C cv hC ecv)
        (ev τ2 st2 X1 x1 hX1 ex1) (ev τ2 st2 X2 x2 hX2 ex2) hD hz2 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inr ox12)
    have st3 : Stab τ3 := fun x hx h1 h2 h3 h4 => by rw [hreg3 x hx h4]; exact st2 x hx h1 h2 h3 h4
    have hN3 : τ3.vars q.N = D := by rw [hreg3 q.N hNS hxN.symm, hN2]
    -- X1 := X2
    obtain ⟨τ4, hr4, hS4, hv4, hfr4, hreg4, _, harr4, hinp4, hout4⟩ :=
      copy_run M q hq l hlc X1 X2 hX1 hX2 hS3 (ev τ3 st3 X1 x1 hX1 ex1)
        (ev τ3 st3 X2 x2 hX2 ex2) hN3 (by omega) (by omega) (Or.inl ox12)
    have st4 : Stab τ4 := fun x hx h1 h2 h3 h4 => by rw [hreg4 x hx h1]; exact st3 x hx h1 h2 h3 h4
    have hj4 : τ4.vars mj = jv := by
      rw [hreg4 mj hmS hmJ, hreg3 mj hmS hmx, hreg2 mj hmS hmJ, hreg1 mj hmS, hjv]
    have hinc : (plus (.var mj) (.lit 1)).evalB B τ4 = some (jv + 1) := by
      unfold plus
      rw [← hj4]
      exact evalB_bin (evalB_var (by rw [hj4]; omega)) (evalB_lit (by omega))
        (by change τ4.vars mj + 1 < B; rw [hj4]; omega)
    have hv5 : ∀ s, val F r q.WS (τ4.setVar mj (jv + 1)) s = val F r q.WS τ4 s :=
      fun s => val_setVar F r hmW τ4 _ s
    refine ⟨τ4.setVar mj (jv + 1), ?_, ⟨Slots.setVar F r hS4 hmS hmW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (hr2.seq (hr3.seq (hr4.seq (Run.assign hinc))))).mono ?_
      unfold mulModStep
      simp only [plus, Expr.size]
      omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx h1 h2 h3 h4
      simp only [vars_setVar, if_neg h3]; exact st4 x hx h1 h2 h3 h4
    · simp only [vars_setVar, if_neg hmN.symm]
      rw [hreg4 q.N hNS (hq.ne_of (by intro h; simp [RNames.list, h])), hN3]
    · intro k hk
      simp only [vars_setVar, if_true]
      rw [hv5, hfr4 (av + k) (by omega) (by omega), hfr3 (av + k) (by omega) (by omega) (by omega), hv2 k hk,
        call_val hc1 (s := av + k) (by omega) (by omega),
        call_val hc1 (s := x1 + k) (by omega) (by omega), hq2, hacc k hk, hxp k hk,
        mulLoop_succ_fst cs p qq jv k hk, vget_eq qq hjlt]
      ring
    · intro k hk
      simp only [vars_setVar, if_true]
      rw [hv5, hv4 k hk, hv3 k hk, mulX_entry hD _ cs _ hcs2 hxp2 k hk]
      simp only [mulLoop_succ_snd]
    · intro s hs ho
      obtain ⟨o1, o2, o3, o4, oa, ox1, ox2⟩ := ho
      rw [hv5, hfr4 s hs ox1, hfr3 s hs o1 ox2, hfr2 s hs oa o3 o4, call_val hc1 hs o2]
      exact hfr s hs ⟨o1, o2, o3, o4, oa, ox1, ox2⟩
    · intro a h1 h2
      simp only [arrs_setVar]
      rw [harr4 a h1 h2, harr3 a h1 h2, harr2 a h1 h2, hc1.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinp4, hinp3, hinp2, hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hout4, hout3, hout2, hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => D - τ.vars mj)
    (mulModStep M C Qe A X1 X2 D) hdef hstep hId
  obtain ⟨hSw, hle, hst, hNw, hacc, _, hfr, harr, hinp, hout⟩ := hIw
  have hjeq : τw.vars mj = D := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_lit (by omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    omega
  rw [hjeq] at hacc
  refine ⟨τw, ?_, hSw, hacc, fun s hs o1 o2 o3 o4 oa ox1 ox2 =>
    hfr s hs ⟨o1, o2, o3, o4, oa, ox1, ox2⟩, hst, hNw, harr, hinp, hout⟩
  have hb : Run B (.assign q.N (.lit D)) τa τb 2 := Run.assign (evalB_lit (by omega))
  have hd : Run B (.assign mj (.lit 0)) τc τd 2 := Run.assign (evalB_lit (by omega))
  refine (hra.seq (hb.seq (hrc.seq (hd.seq hrw)))).mono ?_
  simp only [hτd, vars_setVar, if_true, Nat.sub_zero, List.length_replicate]
  have e2 : (Cond.lt (Expr.var mj) (Expr.lit D)).size = 3 := rfl
  rw [e2, show (1 : ℕ) + 3 = 4 from rfl]
  unfold mulModCost
  omega

end Mathproof.Problem18ClaudeIMPResidue20261001
end

-- Module 805/1686: Mathproof.Meta.Problem18SpecializationSafeElimination20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Polynomial-only, specialization-safe symbolic elimination. Every possible zero pivot is
retained as a literal test in the output tree. -/
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18SpecializationSafeElimination20261001
open Problem18Elimination20260929 Mathproof.Problem18BoundedEncoding20260930
open scoped BigOperators

section Linear
variable {K M ι : Type*} [Field K] [DecidableEq K] [AddCommGroup M] [Module K M]

def fractionFree (p : M →ₗ[K] (ι → K)) (i : ι) (v : M) : M →ₗ[K] M :=
  (p v i) • LinearMap.id - (((LinearMap.proj i).comp p).smulRight v)

@[simp] theorem fractionFree_apply (p : M →ₗ[K] (ι → K)) (i : ι) (v x : M) :
    fractionFree p i v x=(p v i) • x-(p x i) • v := rfl

theorem rowSpan_map (f : M →ₗ[K] M) (vs : List M) :
    rowSpan (K:=K) (vs.map f)=(rowSpan (K:=K) vs).map f := by
  rw [rowSpan,rowSpan,Submodule.map_span]
  congr 1
  ext x
  simp

theorem rowSpan_zero_cons (vs : List M) :
    rowSpan (K:=K) (0::vs)=rowSpan (K:=K) vs := by
  have hset : {v : M | v∈0::vs}=insert 0 {v | v∈vs} := by ext x; simp
  rw [rowSpan,hset]
  exact Submodule.span_insert_zero

/-- A nonzero pivot permits a polynomial-only row update, at every specialization. -/
theorem fractionFree_span_iff (p : M →ₗ[K] (ι → K)) (i : ι) (v x : M) (vs : List M)
    (hv : p v i ≠ 0) :
    x∈rowSpan (K:=K) (v::vs) ↔
      fractionFree p i v x∈rowSpan (K:=K) (vs.map (fractionFree p i v)) := by
  let E:=fractionFree p i v
  have hEv : E v=0 := by simp [E]
  have hmap : (rowSpan (K:=K) (v::vs)).map E=rowSpan (K:=K) (vs.map E) := by
    rw [← rowSpan_map,List.map_cons,hEv,rowSpan_zero_cons]
  constructor
  · intro hx
    rw [← hmap]
    exact ⟨x,hx,rfl⟩
  · intro hx
    have hsub : rowSpan (K:=K) (vs.map E)≤ rowSpan (K:=K) (v::vs) := by
      apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (mem_rowSpan _ _ (List.mem_cons_of_mem _ hz)))
        (Submodule.smul_mem _ _ (mem_rowSpan _ _ List.mem_cons_self))
    have hsum:=Submodule.add_mem _ (hsub hx)
      (Submodule.smul_mem (rowSpan (K:=K) (v::vs)) (p x i)
        (mem_rowSpan _ _ List.mem_cons_self))
    have hp : (p v i) • x∈rowSpan (K:=K) (v::vs) := by
      simpa only [E,fractionFree_apply,sub_add_cancel] using hsum
    exact (Submodule.smul_mem_iff _ hv).mp hp
end Linear

section Syntax
variable {σ R K : Type*} [CommRing R] [Field K]

def interpret (f : R →+* K) (x : σ→K) : PolyExpr σ R → K
  | .const c => f c
  | .var i => x i
  | .add a b => interpret f x a+interpret f x b
  | .mul a b => interpret f x a*interpret f x b

@[simp] theorem interpret_sub (f : R →+* K) (x : σ→K) (a b : PolyExpr σ R) :
    interpret f x (PolyExpr.sub a b)=interpret f x a-interpret f x b := by
  simp [PolyExpr.sub,PolyExpr.neg,interpret,sub_eq_add_neg]

inductive TestTree (σ R : Type*) where
  | accept
  | reject
  | test (p : PolyExpr σ R) (zero nonzero : TestTree σ R)

def TestTree.Holds (f : R →+* K) (x : σ→K) : TestTree σ R → Prop
  | .accept => True
  | .reject => False
  | .test p z n => (interpret f x p=0 ∧ z.Holds f x) ∨
      (interpret f x p≠0 ∧ n.Holds f x)

def zeroTree {c : Nat} (v : Fin c→PolyExpr σ R) : List (Fin c) → TestTree σ R
  | [] => .accept
  | i::is => .test (v i) (zeroTree v is) .reject

def pivotTree {c : Nat} (v : Fin c→PolyExpr σ R)
    (zero : TestTree σ R) (nonzero : Fin c→TestTree σ R) :
    List (Fin c) → TestTree σ R
  | [] => zero
  | i::is => .test (v i) (pivotTree v zero nonzero is) (nonzero i)

def fractionFreeExpr {c : Nat} (v x : Fin c→PolyExpr σ R) (i : Fin c) :
    Fin c→PolyExpr σ R :=
  fun j => PolyExpr.sub (.mul (v i) (x j)) (.mul (x i) (v j))

/-- Fuel is the initial row count. Every branch discards the current row. -/
def spanTree {c : Nat} : Nat → List (Fin c→PolyExpr σ R) →
    (Fin c→PolyExpr σ R) → TestTree σ R
  | 0, _, x => zeroTree x (List.finRange c)
  | _+1, [], x => zeroTree x (List.finRange c)
  | fuel+1, v::vs, x => pivotTree v (spanTree fuel vs x)
      (fun i => spanTree fuel (vs.map (fun w => fractionFreeExpr v w i))
        (fractionFreeExpr v x i)) (List.finRange c)

def interpretRow {c : Nat} (f : R→+*K) (x : σ→K) (v : Fin c→PolyExpr σ R) : Fin c→K :=
  fun i => interpret f x (v i)

theorem zeroTree_correct {c : Nat} (f : R→+*K) (x : σ→K)
    (v : Fin c→PolyExpr σ R) (cs : List (Fin c)) :
    (zeroTree v cs).Holds f x ↔ ∀ i∈cs, interpretRow f x v i=0 := by
  induction cs with
  | nil => simp [zeroTree,TestTree.Holds]
  | cons i cs ih => simp [zeroTree,TestTree.Holds,ih,interpretRow]

theorem zeroTree_full_correct {c : Nat} (f : R→+*K) (x : σ→K)
    (v : Fin c→PolyExpr σ R) :
    (zeroTree v (List.finRange c)).Holds f x ↔ interpretRow f x v=0 := by
  rw [zeroTree_correct]
  simp [funext_iff]

variable [DecidableEq K]
theorem pivotTree_correct {c : Nat} (f : R→+*K) (x : σ→K)
    (v : Fin c→PolyExpr σ R) (z : TestTree σ R) (n : Fin c→TestTree σ R)
    (cs : List (Fin c)) :
    (pivotTree v z n cs).Holds f x ↔
      match pivot cs LinearMap.id (interpretRow f x v) with
      | none => z.Holds f x
      | some i => (n i).Holds f x := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    by_cases hi : interpret f x (v i)=0
    · simpa [pivotTree,TestTree.Holds,pivot,List.find?_cons,interpretRow,hi] using ih
    · simp [pivotTree,TestTree.Holds,pivot,List.find?_cons,interpretRow,hi]

@[simp] theorem fractionFreeExpr_correct {c : Nat} (f : R→+*K) (x : σ→K)
    (v w : Fin c→PolyExpr σ R) (i : Fin c) :
    interpretRow f x (fractionFreeExpr v w i)=
      fractionFree LinearMap.id i (interpretRow f x v) (interpretRow f x w) := by
  ext j
  simp [interpretRow,fractionFreeExpr,interpret,fractionFree_apply]

/-- Exact symbolic span recognition for every coefficient specialization, including every
rank drop. No generic-pivot condition survives in this contract. -/
theorem spanTree_correct {c : Nat} (f : R→+*K) (x : σ→K)
    (fuel : Nat) (rs : List (Fin c→PolyExpr σ R)) (v : Fin c→PolyExpr σ R)
    (hf : rs.length≤fuel) :
    (spanTree fuel rs v).Holds f x ↔
      interpretRow f x v∈rowSpan (K:=K) (rs.map (interpretRow f x)) := by
  induction fuel generalizing rs v with
  | zero =>
    have hr : rs=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst rs
    simp [spanTree,zeroTree_full_correct,rowSpan]
  | succ fuel ih =>
    cases rs with
    | nil => simp [spanTree,zeroTree_full_correct,rowSpan]
    | cons w ws =>
      have hlen : ws.length≤fuel := by simpa using hf
      rw [spanTree,pivotTree_correct]
      cases hp : pivot (List.finRange c) LinearMap.id (interpretRow f x w) with
      | none =>
        have hw : interpretRow f x w=0 :=
          pivot_none (List.finRange c) (by simp)
            (LinearMap.id : (Fin c→K)→ₗ[K](Fin c→K)) (interpretRow f x w) hp
        simpa only [List.map_cons,hw,rowSpan_zero_cons] using ih ws v hlen
      | some i =>
        have hi : interpretRow f x w i≠0 :=
          pivot_some (List.finRange c)
            (LinearMap.id : (Fin c→K)→ₗ[K](Fin c→K)) (interpretRow f x w) i hp
        have hh := ih (ws.map (fun z => fractionFreeExpr w z i))
          (fractionFreeExpr w v i) (by simpa using hlen)
        apply hh.trans
        simpa only [List.map_map,Function.comp_def,fractionFreeExpr_correct,List.map_cons] using
          (fractionFree_span_iff LinearMap.id i (interpretRow f x w)
            (interpretRow f x v) (ws.map (interpretRow f x)) hi).symm
end Syntax
end Mathproof.Problem18SpecializationSafeElimination20261001
end

-- Module 806/1686: Mathproof.Meta.Problem18QuantifierElimination20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact finite clauses and symbolic polynomial coefficient expansion for quantifier elimination.
The final eliminator uses bounded Macaulay matrices and retains all polynomial-zero branches. -/
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18QuantifierElimination20261001
open MvPolynomial
open Problem18SpecializationSafeElimination20261001 Problem18BoundedEncoding20260930
open Problem18EffectiveEliminationBackend20261001 Problem18DenseMonomialEnumeration20260930
  Problem18MacaulayAlgorithm20260930 Problem18MacaulayCorrectness20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929
open scoped BigOperators
variable {σ τ R K : Type*} [CommRing R] [Field K]

abbrev Literal (σ R : Type*) := PolyExpr σ R × Bool
abbrev Clause (σ R : Type*) := List (Literal σ R)
def literalHolds (f : R→+*K) (x : σ→K) (l : Literal σ R) : Prop :=
  if l.2 then interpret f x l.1=0 else interpret f x l.1≠0

def clauseHolds (f : R→+*K) (x : σ→K) (c : Clause σ R) : Prop :=
  ∀ l∈c, literalHolds f x l

def clauses : TestTree σ R → List (Clause σ R)
  | .accept => [[]]
  | .reject => []
  | .test p z n => (clauses z).map (List.cons (p,true)) ++
      (clauses n).map (List.cons (p,false))

theorem clauses_correct (f : R→+*K) (x : σ→K) (T : TestTree σ R) :
    (∃ c∈clauses T, clauseHolds f x c) ↔ T.Holds f x := by
  induction T with
  | accept => simp [clauses,clauseHolds,TestTree.Holds]
  | reject => simp [clauses,TestTree.Holds]
  | test p z n ihz ihn =>
    constructor
    · rintro ⟨c,hc,h⟩
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hc
        have hp:=h (p,true) List.mem_cons_self
        change interpret f x p=0 at hp
        exact Or.inl ⟨hp,ihz.mp ⟨a,ha,fun l hl=>h l (List.mem_cons_of_mem _ hl)⟩⟩
      · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hc
        have hp:=h (p,false) List.mem_cons_self
        change interpret f x p≠0 at hp
        exact Or.inr ⟨hp,ihn.mp ⟨a,ha,fun l hl=>h l (List.mem_cons_of_mem _ hl)⟩⟩
    · rintro (⟨hp,hz⟩|⟨hp,hn⟩)
      · obtain ⟨a,ha,h⟩:=ihz.mpr hz
        refine ⟨(p,true)::a,List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩),?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hp
        · exact h l hl
      · obtain ⟨a,ha,h⟩:=ihn.mpr hn
        refine ⟨(p,false)::a,List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hp
        · exact h l hl

def negate : TestTree σ R → TestTree σ R
  | .accept => .reject
  | .reject => .accept
  | .test p z n => .test p (negate z) (negate n)

theorem negate_correct (f : R→+*K) (x : σ→K) (T : TestTree σ R) :
    (negate T).Holds f x ↔ ¬T.Holds f x := by
  induction T with
  | accept => simp [negate,TestTree.Holds]
  | reject => simp [negate,TestTree.Holds]
  | test p z n ihz ihn =>
    classical
    by_cases hp : interpret f x p=0 <;>
      simp [negate,TestTree.Holds,hp,ihz,ihn]

def disj (S : TestTree σ R) : TestTree σ R → TestTree σ R
  | .accept => .accept
  | .reject => S
  | .test p z n => .test p (disj S z) (disj S n)

theorem disj_correct (f : R→+*K) (x : σ→K) (S T : TestTree σ R) :
    (disj S T).Holds f x ↔ S.Holds f x ∨ T.Holds f x := by
  induction T with
  | accept => simp [disj,TestTree.Holds]
  | reject => simp [disj,TestTree.Holds]
  | test p z n ihz ihn =>
    classical
    by_cases hp : interpret f x p=0 <;> simp [disj,TestTree.Holds,hp,ihz,ihn]

abbrev Sparse (N : Nat) (σ R : Type*) := List (FinExponent N × PolyExpr σ R)

def addExponent {N : Nat} (a b : FinExponent N) : FinExponent N :=
  functionToExponent (fun i => a i+b i)
def unitExponent {N : Nat} (i : Fin N) : FinExponent N :=
  functionToExponent (fun j => if j=i then 1 else 0)
@[simp] theorem addExponent_eq {N : Nat} (a b : FinExponent N) : addExponent a b=a+b := by
  ext i; rfl
@[simp] theorem unitExponent_eq {N : Nat} (i : Fin N) : unitExponent i=Finsupp.single i 1 := by
  ext j; simp [unitExponent,functionToExponent,Finsupp.single_apply,eq_comm]

def sparseMul {N : Nat} (s t : Sparse N σ R) : Sparse N σ R :=
  s.flatMap fun a => t.map fun b => (addExponent a.1 b.1,PolyExpr.mul a.2 b.2)

/-- Actual coefficient expansion separates quantified variables from parameters. -/
def expand {N : Nat} (split : τ→σ⊕Fin N) : PolyExpr τ R → Sparse N σ R
  | .const c => [(0,.const c)]
  | .var i => match split i with
      | .inl j => [(0,.var j)]
      | .inr j => [(unitExponent j,.const 1)]
  | .add a b => expand split a ++ expand split b
  | .mul a b => sparseMul (expand split a) (expand split b)

noncomputable def sparsePolynomial {N : Nat} (f : R→+*K) (x : σ→K) (s : Sparse N σ R) :
    MvPolynomial (Fin N) K := (s.map (fun a => monomial a.1 (interpret f x a.2))).sum

@[simp] theorem sparsePolynomial_append {N : Nat} (f : R→+*K) (x : σ→K)
    (s t : Sparse N σ R) : sparsePolynomial f x (s++t)=sparsePolynomial f x s+sparsePolynomial f x t := by
  simp [sparsePolynomial]

theorem sparsePolynomial_mul {N : Nat} (f : R→+*K) (x : σ→K) (s t : Sparse N σ R) :
    sparsePolynomial f x (sparseMul s t)=sparsePolynomial f x s*sparsePolynomial f x t := by
  induction s with
  | nil => simp [sparseMul,sparsePolynomial]
  | cons a s ih =>
    have ht : sparsePolynomial f x (t.map fun b => (addExponent a.1 b.1,PolyExpr.mul a.2 b.2))=
        monomial a.1 (interpret f x a.2)*sparsePolynomial f x t := by
      clear ih s
      induction t with
      | nil => simp [sparsePolynomial]
      | cons b t iht =>
        simpa only [sparsePolynomial,List.map_cons,List.sum_cons,List.map_map,interpret,
          addExponent_eq,monomial_mul,mul_add] using congrArg
            (fun z => monomial a.1 (interpret f x a.2)*monomial b.1 (interpret f x b.2)+z) iht
    change sparsePolynomial f x
      ((t.map fun b => (addExponent a.1 b.1,PolyExpr.mul a.2 b.2))++sparseMul s t)=_
    rw [sparsePolynomial_append,ht,ih]
    simp only [sparsePolynomial,List.map_cons,List.sum_cons,add_mul]

theorem expand_eval {N : Nat} (split : τ→σ⊕Fin N) (f : R→+*K) (x : σ→K) (y : Fin N→K)
    (p : PolyExpr τ R) :
    eval y (sparsePolynomial f x (expand split p))=
      interpret f (fun i => Sum.elim x y (split i)) p := by
  induction p with
  | const c => simp [expand,sparsePolynomial,interpret]
  | var i =>
    cases hi : split i with
    | inl j => simp [expand,hi,sparsePolynomial,interpret]
    | inr j => simp [expand,hi,sparsePolynomial,interpret,MvPolynomial.eval_monomial]
  | add a b iha ihb => simp [expand,interpret,iha,ihb]
  | mul a b iha ihb => rw [expand,sparsePolynomial_mul,map_mul,iha,ihb]; rfl

def SparseBound {N : Nat} (s : Sparse N σ R) (d : Nat) : Prop :=
  ∀ a∈s, a.1.degree≤d

theorem expand_bound {N : Nat} (split : τ→σ⊕Fin N) (p : PolyExpr τ R) :
    SparseBound (expand split p) p.degree := by
  induction p with
  | const c => simp [SparseBound,expand,PolyExpr.degree]
  | var i =>
    cases hi : split i <;> simp [SparseBound,expand,hi,PolyExpr.degree,Finsupp.degree_single]
  | add a b iha ihb =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (iha t ht).trans (Nat.le_max_left _ _)
    · exact (ihb t ht).trans (Nat.le_max_right _ _)
  | mul a b iha ihb =>
    intro t ht
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    simpa only [PolyExpr.degree,addExponent_eq,map_add] using Nat.add_le_add (iha u hu) (ihb v hv)

theorem sparsePolynomial_degree {N : Nat} (f : R→+*K) (x : σ→K)
    (s : Sparse N σ R) (d : Nat) (hs : SparseBound s d) :
    (sparsePolynomial f x s).totalDegree≤d := by
  induction s with
  | nil => simp [sparsePolynomial]
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have ht := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_monomial_le _ _).trans ha) ht)

def sparseCoefficient {N : Nat} (a : FinExponent N) (s : Sparse N σ R) : PolyExpr σ R :=
  PolyExpr.sum (s.map fun t => if t.1=a then t.2 else .const 0)

theorem interpret_sum (f : R→+*K) (x : σ→K) (ps : List (PolyExpr σ R)) :
    interpret f x (PolyExpr.sum ps)=(ps.map (interpret f x)).sum := by
  induction ps with
  | nil => simp [PolyExpr.sum,PolyExpr.zero,interpret]
  | cons p ps ih => simp [PolyExpr.sum,interpret,ih]

theorem sparseCoefficient_correct {N : Nat} (f : R→+*K) (x : σ→K)
    (a : FinExponent N) (s : Sparse N σ R) :
    interpret f x (sparseCoefficient a s)=(sparsePolynomial f x s).coeff a := by
  induction s with
  | nil => simp [sparseCoefficient,PolyExpr.sum,PolyExpr.zero,sparsePolynomial,interpret]
  | cons t s ih =>
    simp only [sparseCoefficient,sparsePolynomial,List.map_cons,PolyExpr.sum,List.sum_cons,
      interpret,MvPolynomial.coeff_add]
    change interpret f x (PolyExpr.sum (s.map fun t => if t.1=a then t.2 else .const 0))=
      (s.map (fun t => monomial t.1 (interpret f x t.2))).sum.coeff a at ih
    rw [ih]
    by_cases ht : t.1=a <;> simp [ht,coeff_monomial,eq_comm,interpret]

def denseExpressions {N : Nat} (d : Nat) (s : Sparse N σ R) :
    Vector (PolyExpr σ R) (boundedExponents N d).length :=
  Vector.ofFn fun i => sparseCoefficient ((boundedExponents N d)[i.val]) s

def interpretVector {n : Nat} (f : R→+*K) (x : σ→K) (v : Vector (PolyExpr σ R) n) : Vector K n :=
  Vector.ofFn fun i => interpret f x v[i.val]

theorem denseExpressions_valid {N : Nat} (f : R→+*K) (x : σ→K) (d : Nat)
    (s : Sparse N σ R) (hs : SparseBound s d) :
    ValidDenseInput d (interpretVector f x (denseExpressions d s)) (sparsePolynomial f x s) := by
  refine ⟨sparsePolynomial_degree f x s d hs,?_⟩
  intro i
  simpa only [interpretVector,denseExpressions,Vector.getElem_ofFn] using
    sparseCoefficient_correct f x ((boundedExponents N d)[i.val]) s

def expressionCoefficient {N : Nat} (d : Nat)
    (v : Vector (PolyExpr σ R) (boundedExponents N d).length) (a : FinExponent N) : PolyExpr σ R :=
  let i := (boundedExponents N d).idxOf a
  if h : i<(boundedExponents N d).length then v[i] else .const 0

variable [DecidableEq K]
theorem expressionCoefficient_correct {N : Nat} (f : R→+*K) (x : σ→K) (d : Nat)
    (v : Vector (PolyExpr σ R) (boundedExponents N d).length) (a : FinExponent N) :
    interpret f x (expressionCoefficient d v a)=inputCoefficient d (interpretVector f x v) a := by
  simp only [expressionCoefficient,inputCoefficient]
  split_ifs <;> simp [interpretVector,interpret]

def symbolicShiftedRow {N : Nat} (d B : Nat)
    (v : Vector (PolyExpr σ R) (boundedExponents N d).length) (a : FinExponent N) :
    Fin (boundedExponents N B).length→PolyExpr σ R :=
  fun i => let b := (boundedExponents N B)[i.val]
    if a≤b then expressionCoefficient d v (subtractExponent b a) else .const 0

theorem symbolicShiftedRow_correct {N : Nat} (f : R→+*K) (x : σ→K) (d B : Nat)
    (v : Vector (PolyExpr σ R) (boundedExponents N d).length) (a : FinExponent N) :
    interpretRow f x (symbolicShiftedRow d B v a)=
      read (shiftedRow d B (interpretVector f x v) a) := by
  ext i
  simp only [interpretRow,symbolicShiftedRow,shiftedRow,read_ofFn]
  split_ifs
  · exact expressionCoefficient_correct f x d v _
  · exact map_zero f

def symbolicRows {N : Nat} (d E : Nat)
    (vs : List (Vector (PolyExpr σ R) (boundedExponents N d).length)) :
    List (Fin (boundedExponents N (d+E)).length→PolyExpr σ R) :=
  vs.flatMap fun v => (multiplierExponents N E).map (symbolicShiftedRow d (d+E) v)

theorem symbolicRows_correct {N : Nat} (f : R→+*K) (x : σ→K) (d E : Nat)
    (vs : List (Vector (PolyExpr σ R) (boundedExponents N d).length)) :
    (symbolicRows d E vs).map (interpretRow f x)=
      (macaulayRows d E (vs.map (interpretVector f x))).map read := by
  induction vs with
  | nil => simp [symbolicRows,macaulayRows]
  | cons v vs ih =>
    simp only [symbolicRows,macaulayRows,List.flatMap_cons,List.map_cons,List.map_append,
      List.map_map] at *
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact symbolicShiftedRow_correct f x d (d+E) v a

def symbolicTargetRow {N : Nat} (t B : Nat)
    (v : Vector (PolyExpr σ R) (boundedExponents N t).length) :
    Fin (boundedExponents N B).length→PolyExpr σ R :=
  fun i => expressionCoefficient t v ((boundedExponents N B)[i.val])

theorem symbolicTargetRow_correct {N : Nat} (f : R→+*K) (x : σ→K) (t B : Nat)
    (v : Vector (PolyExpr σ R) (boundedExponents N t).length) :
    interpretRow f x (symbolicTargetRow t B v)=read (targetRow t B (interpretVector f x v)) := by
  ext i
  simpa only [interpretRow,symbolicTargetRow,targetRow,read_ofFn] using
    expressionCoefficient_correct f x t v ((boundedExponents N B)[i.val])

/-- The literal polynomial-test tree for the exact effective membership backend. -/
def symbolicMembership {N : Nat} (d t : Nat)
    (vs : List (Vector (PolyExpr σ R) (boundedExponents N d).length))
    (p : Vector (PolyExpr σ R) (boundedExponents N t).length) : TestTree σ R :=
  let E:=certificateDegree N d t
  let rs:=symbolicRows d E vs
  spanTree rs.length rs (symbolicTargetRow t (d+E) p)

theorem symbolicMembership_correct {N : Nat} (f : R→+*K) (x : σ→K) (d t : Nat)
    (vs : List (Vector (PolyExpr σ R) (boundedExponents N d).length))
    (p : Vector (PolyExpr σ R) (boundedExponents N t).length) :
    (symbolicMembership d t vs p).Holds f x ↔
      (membershipCertificate d t (vs.map (interpretVector f x)) (interpretVector f x p)).member=true := by
  unfold symbolicMembership
  rw [spanTree_correct f x _ _ _ (le_refl _),symbolicRows_correct,symbolicTargetRow_correct]
  exact (arrayCertificate_member _ _).symm

def symbolicUnit (N : Nat) : Vector (PolyExpr σ R) (boundedExponents N 0).length :=
  Vector.ofFn fun i => .const (if (boundedExponents N 0)[i.val]=0 then 1 else 0)

theorem symbolicUnit_correct (N : Nat) (f : R→+*K) (x : σ→K) :
    interpretVector f x (symbolicUnit N)=unitTarget N := by
  apply Vector.ext
  intro i hi
  simp only [interpretVector,symbolicUnit,unitTarget,constantRow,Vector.getElem_ofFn,interpret]
  split_ifs <;> simp

/-- Actual existential elimination for bounded parametric polynomial equations. -/
def parametricFeasible {N : Nat} (d : Nat) (ss : List (Sparse N σ R)) : TestTree σ R :=
  negate (symbolicMembership d 0 (ss.map (denseExpressions d)) (symbolicUnit N))

theorem parametricFeasible_correct {N : Nat} [IsAlgClosed K]
    (f : R→+*K) (x : σ→K) (d : Nat) (ss : List (Sparse N σ R))
    (hs : ∀ s∈ss, SparseBound s d) :
    (parametricFeasible d ss).Holds f x ↔
      ∃ y : Fin N→K, ∀ s∈ss, eval y (sparsePolynomial f x s)=0 := by
  let vs:=(ss.map (denseExpressions d)).map (interpretVector f x)
  let fs:=ss.map (sparsePolynomial f x)
  have hv : List.Forall₂ (ValidDenseInput d) vs fs := by
    dsimp [vs,fs]
    induction ss with
    | nil => exact .nil
    | cons s ss ih =>
      exact .cons (denseExpressions_valid f x d s (hs s List.mem_cons_self))
        (ih (fun t ht => hs t (List.mem_cons_of_mem s ht)))
  rw [parametricFeasible,negate_correct,symbolicMembership_correct,symbolicUnit_correct]
  change ¬(nullstellensatzCertificate d vs).member=true ↔ _
  rw [nullstellensatzCertificate_correct d vs fs hv (L:=K),not_not]
  simp only [fs,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,aeval_eq_eval]

end Mathproof.Problem18QuantifierElimination20261001
end

-- Module 807/1686: Mathproof.Meta.Problem18ExpressionCoefficientBackend20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact formal coefficient arrays, their actual evaluation counters, and zero-set compression. -/
namespace Mathproof.Problem18ExpressionCoefficientBackend20261001
open scoped BigOperators
open MvPolynomial Problem18BoundedEncoding20260930 Problem18QuantifierElimination20261001
  Problem18SpecializationSafeElimination20261001 Problem18DenseMonomialEnumeration20260930
  Problem18MacaulayAlgorithm20260930 Problem18PolynomialCompression20261001
  Problem18ArrayElimination20260929
open Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {K R σ τ : Type*} [Field K] [CommRing R] {n d : Nat}

theorem boundedFunctions_nodup (n d : Nat) : (boundedFunctions n d).Nodup := by
  induction n with
  | zero=>simp [boundedFunctions]
  | succ n ih=>
    apply List.nodup_flatMap.mpr
    constructor
    · intro a ha
      apply ih.map
      intro f g h
      funext j
      exact congrFun h j.succ
    · apply (List.nodup_finRange (d+1)).imp
      intro a b hab x hx hy
      obtain ⟨f,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨g,_,hg⟩:=List.mem_map.mp hy
      apply hab
      apply Fin.ext
      exact (congrFun hg 0).symm

theorem boundedExponents_nodup (n d : Nat) : (boundedExponents n d).Nodup :=
  (boundedFunctions_nodup n d).map (fun f g h=>by
    funext i
    exact congrArg (fun e:FinExponent n=>e i) h)

theorem denseEval_valid (x : Fin n→K) (v : DenseInput n d K) (p : MvPolynomial (Fin n) K)
    (hv : ValidDenseInput d v p) : denseEval x (read v)=eval x p := by
  have hs:p.support⊆(boundedExponents n d).toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (bounded_support_mem p hv.1 ha)
  have he : (∑a∈(boundedExponents n d).toFinset,monomial a (p.coeff a))=p := by
    calc
      _=∑a∈p.support,monomial a (p.coeff a) := (Finset.sum_subset hs (by
        intro a ha hn
        have hz:p.coeff a=0:=by simpa only [mem_support_iff,not_not] using hn
        simp only [hz,monomial_zero])).symm
      _=p:=support_sum_monomial_coeff p
  have hev:=congrArg (eval x) he
  simp only [map_sum,eval_monomial] at hev
  rw [←hev]
  simp only [denseEval,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  simp_rw [show ∀i:Fin (boundedExponents n d).length,read v i=p.coeff ((boundedExponents n d)[i.val])
    from fun i=>hv.2 i]
  rw [Fin.sum_univ_fun_getElem (boundedExponents n d)
    (fun a=>(∏j:Fin n,x j^a j)*p.coeff a),←List.sum_toFinset _ (boundedExponents_nodup n d)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finsupp.prod_fintype _ _ (fun i=>pow_zero (x i))]
  exact mul_comm _ _

/-- Each actual primitive field operation is charged in the returned counter. -/
def interpretCounted (f : R→+*K) (x : σ→K) : PolyExpr σ R→K×Nat
  | .const c=>(f c,0)
  | .var i=>(x i,0)
  | .add a b=>let u:=interpretCounted f x a; let v:=interpretCounted f x b
      (u.1+v.1,u.2+v.2+1)
  | .mul a b=>let u:=interpretCounted f x a; let v:=interpretCounted f x b
      (u.1*v.1,u.2+v.2+1)

def operationNodes : PolyExpr σ R→Nat
  | .const _=>0
  | .var _=>0
  | .add a b=>operationNodes a+operationNodes b+1
  | .mul a b=>operationNodes a+operationNodes b+1

theorem interpretCounted_correct (f : R→+*K) (x : σ→K) (p : PolyExpr σ R) :
    (interpretCounted f x p).1=interpret f x p ∧ (interpretCounted f x p).2=operationNodes p := by
  induction p <;> simp_all [interpretCounted,interpret,operationNodes]

def evaluateVector {m : Nat} (f : R→+*K) (x : σ→K) (v : Vector (PolyExpr σ R) m) : Vector K m×Nat :=
  let a:=v.map (interpretCounted f x)
  (a.map Prod.fst,(a.toList.map Prod.snd).sum)

theorem evaluateVector_value {m : Nat} (f : R→+*K) (x : σ→K) (v : Vector (PolyExpr σ R) m) :
    (evaluateVector f x v).1=interpretVector f x v := by
  ext i hi
  simp [evaluateVector,interpretVector,(interpretCounted_correct f x _).1]

theorem evaluateVector_cost {m : Nat} (f : R→+*K) (x : σ→K) (v : Vector (PolyExpr σ R) m) :
    (evaluateVector f x v).2=(v.toList.map operationNodes).sum := by
  simp only [evaluateVector,Vector.toList_map,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact (interpretCounted_correct f x p).2

/-- Expansion work grows additively under sums, so long tensor dimensions do not
enter an exponential bound. -/
def expansionMass : PolyExpr σ R→Nat
  | .const _=>1
  | .var _=>1
  | .add a b=>expansionMass a+expansionMass b
  | .mul a b=>2*expansionMass a*expansionMass b

def sparseWork (s : Sparse n σ R) : Nat := s.length+(s.map (fun a=>operationNodes a.2)).sum

@[simp] theorem sparseWork_nil : sparseWork ([]:Sparse n σ R)=0 := rfl
@[simp] theorem sparseWork_cons (a : FinExponent n×PolyExpr σ R) (s : Sparse n σ R) :
    sparseWork (a::s)=(operationNodes a.2+1)+sparseWork s := by
  simp only [sparseWork,List.length_cons,List.map_cons,List.sum_cons]
  omega
@[simp] theorem sparseWork_append (s t : Sparse n σ R) : sparseWork (s++t)=sparseWork s+sparseWork t := by
  simp only [sparseWork,List.length_append,List.map_append,List.sum_append]
  omega

theorem sparseWork_mul (s t : Sparse n σ R) : sparseWork (sparseMul s t)≤2*sparseWork s*sparseWork t := by
  have hm (a : FinExponent n×PolyExpr σ R) :
      sparseWork (t.map fun b=>(addExponent a.1 b.1,PolyExpr.mul a.2 b.2))≤
        2*(operationNodes a.2+1)*sparseWork t := by
    induction t with
    | nil=>simp
    | cons b t ih=>
      simp only [List.map_cons,sparseWork_cons,operationNodes] at *
      nlinarith
  induction s with
  | nil=>simp [sparseMul]
  | cons a s ih=>
    change sparseWork ((t.map fun b=>(addExponent a.1 b.1,PolyExpr.mul a.2 b.2))++sparseMul s t)≤_
    rw [sparseWork_append,sparseWork_cons]
    have hh:=hm a
    nlinarith

theorem expand_work (split : τ→σ⊕Fin n) (p : PolyExpr τ R) :
    sparseWork (expand split p)≤expansionMass p := by
  induction p with
  | const c=>simp [Problem18QuantifierElimination20261001.expand,sparseWork,operationNodes,expansionMass]
  | var i=>cases hi:split i <;> simp [Problem18QuantifierElimination20261001.expand,hi,sparseWork,operationNodes,expansionMass]
  | add a b iha ihb=>simpa only [Problem18QuantifierElimination20261001.expand,sparseWork_append,expansionMass] using Nat.add_le_add iha ihb
  | mul a b iha ihb=>exact (sparseWork_mul _ _).trans (by
      change 2*_*_≤2*expansionMass a*expansionMass b
      gcongr)

theorem sparseCoefficient_work (a : FinExponent n) (s : Sparse n σ R) :
    operationNodes (sparseCoefficient a s)≤ sparseWork s := by
  induction s with
  | nil=>simp [sparseCoefficient,PolyExpr.sum,PolyExpr.zero,operationNodes,sparseWork]
  | cons b s ih=>
    simp only [sparseCoefficient,List.map_cons,PolyExpr.sum,operationNodes,sparseWork_cons] at *
    split_ifs <;> (try simp only [operationNodes]) <;> omega

/-- A fixed coefficient template is evaluated with a parameter-independent counter. -/
def templateRows (p : PolyExpr (σ⊕Fin n) R) (d : Nat) : Vector (PolyExpr σ R) (boundedExponents n d).length :=
  denseExpressions d (expand id p)

def templateCost (p : PolyExpr (σ⊕Fin n) R) (d : Nat) : Nat :=
  ((templateRows p d).toList.map operationNodes).sum

def evaluateTemplate (f : R→+*K) (x : σ→K) (p : PolyExpr (σ⊕Fin n) R) (d : Nat) :
    DenseInput n d K×Nat := evaluateVector f x (templateRows p d)

theorem evaluateTemplate_cost (f : R→+*K) (x : σ→K) (p : PolyExpr (σ⊕Fin n) R) (d : Nat) :
    (evaluateTemplate f x p d).2=templateCost p d := evaluateVector_cost f x _

theorem templateCost_bound (p : PolyExpr (σ⊕Fin n) R) (d : Nat) :
    templateCost p d≤(d+1)^n*expansionMass p := by
  have h (v : List (PolyExpr σ R)) (hv : ∀r∈v,operationNodes r≤expansionMass p) :
      (v.map operationNodes).sum≤v.length*expansionMass p := by
    induction v with
    | nil=>simp
    | cons r v ih=>
      have hr:=hv r List.mem_cons_self
      have ht:=ih (fun t ht=>hv t (List.mem_cons_of_mem r ht))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hh:=h (templateRows p d).toList (by
    intro r hr
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hr
    subst r
    simp only [templateRows,denseExpressions,Vector.getElem_toList,Vector.getElem_ofFn]
    exact (sparseCoefficient_work _ _).trans (expand_work id p))
  simpa only [templateCost,Vector.length_toList,boundedExponents_length] using hh

theorem evaluateTemplate_valid (f : R→+*K) (x : σ→K) (p : PolyExpr (σ⊕Fin n) R) (d : Nat)
    (h : SparseBound (expand id p) d) :
    ValidDenseInput d (evaluateTemplate f x p d).1 (sparsePolynomial f x (expand id p)) := by
  rw [evaluateTemplate,evaluateVector_value]
  exact denseExpressions_valid f x d _ h

theorem evaluateTemplate_eval (f : R→+*K) (x : σ→K) (p : PolyExpr (σ⊕Fin n) R) (d : Nat)
    (h : SparseBound (expand id p) d) (y : Fin n→K) :
    denseEval y (read (evaluateTemplate f x p d).1)=interpret f (Sum.elim x y) p := by
  rw [denseEval_valid y _ _ (evaluateTemplate_valid f x p d h),expand_eval]
  rfl

variable [DecidableEq K]

/-- Evaluate the coefficient arrays once, then run the certified row selector. -/
def compressTemplates (f : R→+*K) (x : σ→K) (ps : List (PolyExpr (σ⊕Fin n) R)) (d : Nat) :
    List (DenseInput n d K)×Nat :=
  let rows:=ps.map (fun p=>evaluateTemplate f x p d)
  let reduced:=compress (rows.map Prod.fst)
  (reduced.1,(rows.map Prod.snd).sum+reduced.2)

theorem compressTemplates_correct (f : R→+*K) (x : σ→K)
    (ps : List (PolyExpr (σ⊕Fin n) R)) (d : Nat)
    (hd : ∀p∈ps,p.degree≤d) :
    (compressTemplates f x ps d).1.length≤(d+1)^n ∧
    (compressTemplates f x ps d).2≤
      (ps.map (fun p=>templateCost p d)).sum+ps.length*testBudget ((d+1)^n) ∧
    ∀y:Fin n→K,
      (∀v∈(compressTemplates f x ps d).1,denseEval y (read v)=0) ↔
      ∀p∈ps,interpret f (Sum.elim x y) p=0 := by
  have hbound (p) (hp:p∈ps) : SparseBound (expand id p) d :=
    fun a ha=>(expand_bound id p a ha).trans (hd p hp)
  have hh:=formal_polynomial_compression
    ((ps.map (fun p=>evaluateTemplate f x p d)).map Prod.fst)
  refine ⟨hh.1,?_,?_⟩
  · have hc : ((ps.map (fun p=>evaluateTemplate f x p d)).map Prod.snd).sum=
        (ps.map (fun p=>templateCost p d)).sum := by
      simp only [List.map_map,Function.comp_def,evaluateTemplate_cost]
    change _+_≤_
    rw [hc]
    simpa only [List.length_map] using Nat.add_le_add_left hh.2.1 _
  · intro y
    change (∀v∈(compress _).1,denseEval y (read v)=0) ↔ _
    rw [hh.2.2 y]
    simp only [List.forall_mem_map]
    exact forall₂_congr fun p hp=>by rw [evaluateTemplate_eval f x p d (hbound p hp) y]

end Mathproof.Problem18ExpressionCoefficientBackend20261001
end

-- Module 808/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPHalve20261001
section
/-!
# Counting the binary digits of a register

`halveCom t s` halves `t` until it is zero, counting the halvings in `s`.  From `t = Q`, `s = 0`
it ends with `s = sv` where `Q / 2^sv = 0` and `Q / 2^k ≠ 0` for `k < sv`, after `size Q`
iterations.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPHalve20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def halveCom (t s : String) : Com :=
  .while (.lt (.lit 0) (.var t))
    (.seq (.assign t (.bin .div (.var t) (.lit 2))) (.assign s (plus (.var s) (.lit 1))))

theorem size_half_lt {t : ℕ} (ht : 0 < t) : Nat.size (t / 2) < Nat.size t := by
  have h1 : 0 < Nat.size t := Nat.size_pos.mpr ht
  have h2 := Nat.lt_size_self t
  have h3 : t / 2 < 2 ^ (Nat.size t - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, Nat.sub_add_cancel h1]; exact h2
  have := Nat.size_le.mpr h3
  omega

theorem size_le_self (Q : ℕ) : Nat.size Q ≤ Q := Nat.size_le.mpr Nat.lt_two_pow_self

/-- **Counting binary digits.** -/
theorem halve_run (q : RNames) (t s : String) (htS : t ∉ regNames r) (hsS : s ∉ regNames r)
    (htW : t ≠ q.WS) (hsW : s ≠ q.WS) (hts : t ≠ s) {B Sn Q : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) (ht : σ.vars t = Q) (hs : σ.vars s = 0) (hQB : Q < B) (hB2 : 2 < B) :
    ∃ τ sv, Run B (halveCom t s) σ τ (12 * Nat.size Q + 4) ∧ Slots F r q.WS Sn B τ ∧
      τ.vars s = sv ∧ Q / 2 ^ sv = 0 ∧ (∀ k < sv, Q / 2 ^ k ≠ 0) ∧ sv ≤ Nat.size Q ∧
      (∀ x, x ≠ t → x ≠ s → τ.vars x = σ.vars x) ∧ (∀ u, val F r q.WS τ u = val F r q.WS σ u) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hsz := size_le_self Q
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars t = Q / 2 ^ τ.vars s ∧ (∀ k < τ.vars s, Q / 2 ^ k ≠ 0) ∧
    τ.vars s ≤ Nat.size Q ∧
    (∀ x, x ≠ t → x ≠ s → τ.vars x = σ.vars x) ∧ (∀ u, val F r q.WS τ u = val F r q.WS σ u) ∧
    τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I σ := by
    refine ⟨hS, by rw [ht, hs]; simp, by rw [hs]; intro k hk; omega, by rw [hs]; omega,
      fun _ _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.lit 0) (.var t)).evalB B τ = some b := by
    intro τ hτ
    have : τ.vars t ≤ Q := by rw [hτ.2.1]; exact Nat.div_le_self _ _
    exact ⟨_, evalB_condLt (evalB_lit (by omega)) (evalB_var (by omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.lit 0) (.var t)).evalB B τ = some true →
      ∃ τ', Run B (.seq (.assign t (.bin .div (.var t) (.lit 2)))
        (.assign s (plus (.var s) (.lit 1)))) τ τ' 8 ∧ I τ' ∧
        Nat.size (τ'.vars t) < Nat.size (τ.vars t) := by
    intro τ hτ hc
    obtain ⟨hSτ, htv, hall, hsle, hregs, hval, harr, hinp, hout⟩ := hτ
    have htQ : τ.vars t ≤ Q := by rw [htv]; exact Nat.div_le_self _ _
    have hpos : 0 < τ.vars t := by
      rw [evalB_condLt (evalB_lit (by omega)) (evalB_var (by omega))] at hc
      simpa using hc
    have hsQ : τ.vars s < Nat.size Q := by
      apply Nat.lt_size.mpr
      by_contra hlt
      push Not at hlt
      rw [htv, Nat.div_eq_of_lt hlt] at hpos
      omega
    set τ1 := τ.setVar t (τ.vars t / 2) with hτ1
    have e1 : (Expr.bin .div (.var t) (.lit 2)).evalB B τ = some (τ.vars t / 2) :=
      evalB_bin (evalB_var (by omega)) (evalB_lit (by omega))
        (by change τ.vars t / 2 < B; exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt htQ hQB))
    have hs1 : τ1.vars s = τ.vars s := by simp [hτ1, Ne.symm hts]
    have e2 : (plus (.var s) (.lit 1)).evalB B τ1 = some (τ.vars s + 1) := by
      unfold plus
      rw [← hs1]
      exact evalB_bin (evalB_var (by rw [hs1]; omega)) (evalB_lit (by omega))
        (by change τ1.vars s + 1 < B; rw [hs1]; omega)
    refine ⟨τ1.setVar s (τ.vars s + 1), (Run.assign e1).seq (Run.assign e2), ⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Slots.setVar F r (Slots.setVar F r hSτ htS htW _) hsS hsW _
    · simp only [hτ1, vars_setVar, if_true, if_neg hts]
      rw [htv, Nat.div_div_eq_div_mul, pow_succ]
    · intro k hk
      simp only [hτ1, vars_setVar, if_true] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · exact hall k hk
      · rw [hk, ← htv]; omega
    · simp only [hτ1, vars_setVar, if_true]; omega
    · intro x h1 h2
      simp only [hτ1, vars_setVar, if_neg h1, if_neg h2]; exact hregs x h1 h2
    · intro u
      rw [val_setVar F r hsW, hτ1, val_setVar F r htW]; exact hval u
    · simp only [hτ1, arrs_setVar]; exact harr
    · simp only [hτ1, inp_setVar]; exact hinp
    · simp only [hτ1, out_setVar]; exact hout
    · simp only [hτ1, vars_setVar, if_true, if_neg hts]; exact size_half_lt hpos
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => Nat.size (τ.vars t)) 8 hdef hstep hI0
  obtain ⟨hSw, htv, hall, hsle, hregs, hval, harr, hinp, hout⟩ := hIw
  have htQ : τw.vars t ≤ Q := by rw [htv]; exact Nat.div_le_self _ _
  have ht0 : τw.vars t = 0 := by
    rw [evalB_condLt (evalB_lit (by omega)) (evalB_var (by omega))] at hcw
    simpa using hcw
  refine ⟨τw, τw.vars s, ?_, hSw, rfl, by rw [← htv]; exact ht0, hall, hsle, hregs, hval, harr,
    hinp, hout⟩
  refine hrw.mono ?_
  have e : (Cond.lt (Expr.lit 0) (Expr.var t)).size = 3 := rfl
  simp only [ht, e]
  omega

end Mathproof.Problem18ClaudeIMPHalve20261001
end

-- Module 809/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPFrobMath20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Binary powering from the most significant bit

`powP cs x Q = (powBits cs x Q.bits).1` satisfies `powP 0 = oneVec` and, for `Q ≠ 0`,
`powP Q = sq (powP (Q / 2))` times `x` when `Q` is odd.  A loop over `k` from `size Q` down to
`0` keeping `powP (Q / 2^k)` therefore computes `frobeniusResidue`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPFrobMath20261001

open Mathproof.Problem18FiniteParameterDecision20261001

variable {K : Type*} [Field K] [DecidableEq K]

theorem bits_of_ne_zero {Q : ℕ} (hQ : Q ≠ 0) : Q.bits = decide (Q % 2 = 1) :: (Q / 2).bits := by
  rcases Nat.mod_two_eq_zero_or_one Q with h | h
  · have hQ2 : Q = 2 * (Q / 2) := by omega
    have hne : Q / 2 ≠ 0 := by omega
    conv_lhs => rw [hQ2]
    rw [Nat.bit0_bits _ hne, h]
    simp
  · have hQ2 : Q = 2 * (Q / 2) + 1 := by omega
    conv_lhs => rw [hQ2]
    rw [Nat.bit1_bits, h]
    simp

/-- The residue `x^Q` as computed by `powBits`. -/
def powP {D : ℕ} (cs x : Vector K D) (Q : ℕ) : Vector K D := (powBits cs x Q.bits).1

theorem powP_zero {D : ℕ} (cs x : Vector K D) : powP cs x 0 = oneVec D := by
  simp [powP, powBits]

theorem powP_ne_zero {D : ℕ} (cs x : Vector K D) {Q : ℕ} (hQ : Q ≠ 0) :
    powP cs x Q = if Q % 2 = 1 then
        (mulMod cs (mulMod cs (powP cs x (Q / 2)) (powP cs x (Q / 2))).1 x).1
      else (mulMod cs (powP cs x (Q / 2)) (powP cs x (Q / 2))).1 := by
  unfold powP
  rw [bits_of_ne_zero hQ]
  simp only [powBits]
  by_cases h : Q % 2 = 1 <;> simp [h]

theorem frobeniusResidue_powP {D : ℕ} (cs : Vector K D) (Q : ℕ) :
    (frobeniusResidue cs Q).1 = powP cs (mulX cs (oneVec D)).1 Q := rfl

theorem div_pow_succ (Q k : ℕ) : Q / 2 ^ k / 2 = Q / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

end Mathproof.Problem18ClaudeIMPFrobMath20261001
end

-- Module 815/1686: Mathproof.Meta.Problem18QuantifiedFormulaElimination20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Recursive algebraic-closure quantifier elimination with literal output clauses.
Coefficient data are free parameters in fixed integer formula templates. -/
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18QuantifiedFormulaElimination20261001
open MvPolynomial Problem18QuantifierElimination20261001
  Problem18SpecializationSafeElimination20261001 Problem18BoundedEncoding20260930
open scoped BigOperators
variable {σ τ R K : Type*} [CommRing R] [Field K]

def reindex (u : σ→τ) : PolyExpr σ R→PolyExpr τ R
  | .const c => .const c
  | .var i => .var (u i)
  | .add a b => .add (reindex u a) (reindex u b)
  | .mul a b => .mul (reindex u a) (reindex u b)

theorem interpret_reindex (f : R→+*K) (x : τ→K) (u : σ→τ) (p : PolyExpr σ R) :
    interpret f x (reindex u p)=interpret f (x ∘ u) p := by
  induction p <;> simp_all [reindex,interpret]

def exprProduct : List (PolyExpr σ R)→PolyExpr σ R
  | [] => .const 1
  | p::ps => .mul p (exprProduct ps)

theorem interpret_product_ne_zero (f : R→+*K) (x : σ→K) (ps : List (PolyExpr σ R)) :
    interpret f x (exprProduct ps)≠0 ↔ ∀ p∈ps, interpret f x p≠0 := by
  induction ps with
  | nil => simp [exprProduct,interpret]
  | cons p ps ih => simp [exprProduct,interpret,mul_ne_zero_iff,ih]

def zeroExpressions (c : Clause σ R) : List (PolyExpr σ R) :=
  c.filterMap fun l => if l.2 then some l.1 else none
def nonzeroExpressions (c : Clause σ R) : List (PolyExpr σ R) :=
  c.filterMap fun l => if l.2 then none else some l.1

theorem clauseHolds_split (f : R→+*K) (x : σ→K) (c : Clause σ R) :
    clauseHolds f x c ↔
      (∀ p∈zeroExpressions c, interpret f x p=0) ∧
      (∀ p∈nonzeroExpressions c, interpret f x p≠0) := by
  induction c with
  | nil => simp [clauseHolds,zeroExpressions,nonzeroExpressions]
  | cons l c ih =>
    rcases l with ⟨p,b⟩
    cases b <;> simp_all [clauseHolds,literalHolds,zeroExpressions,nonzeroExpressions]
    <;> tauto

theorem clauseHolds_product (f : R→+*K) (x : σ→K) (c : Clause σ R) :
    clauseHolds f x c ↔
      (∀ p∈zeroExpressions c, interpret f x p=0) ∧
      interpret f x (exprProduct (nonzeroExpressions c))≠0 := by
  rw [interpret_product_ne_zero,clauseHolds_split]

def equationExpressions (c : Clause σ R) : List (PolyExpr (σ⊕Unit) R) :=
  (zeroExpressions c).map (reindex Sum.inl) ++
    [PolyExpr.sub (.mul (.var (.inr ()))
      (reindex Sum.inl (exprProduct (nonzeroExpressions c)))) (.const 1)]

theorem equationExpressions_correct (f : R→+*K) (x : σ→K) (b : K) (c : Clause σ R) :
    (∀ p∈equationExpressions c, interpret f (Sum.elim x (fun _=>b)) p=0) ↔
      (∀ p∈zeroExpressions c, interpret f x p=0) ∧
      b*interpret f x (exprProduct (nonzeroExpressions c))=1 := by
  simp only [equationExpressions,List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton]
  simp [interpret_sub,interpret,interpret_reindex,Function.comp_def,sub_eq_zero]

def maxDegree : List (PolyExpr σ R)→Nat
  | [] => 0
  | p::ps => max p.degree (maxDegree ps)

theorem degree_le_maxDegree (ps : List (PolyExpr σ R)) (p : PolyExpr σ R) (hp : p∈ps) :
    p.degree≤ maxDegree ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_max_left _ _
    · exact (ih hp).trans (Nat.le_max_right _ _)

/-- Coordinate zero is the quantified variable; coordinate one is the uniquely determined inverse. -/
def splitExtended (n : Nat) : (Fin (n+1)⊕Unit)→Fin n⊕Fin 2
  | .inl i => Fin.cases (.inr 0) (fun j=>.inl j) i
  | .inr _ => .inr 1

theorem splitExtended_environment {n : Nat} (x : Fin n→K) (y : Fin 2→K) :
    (fun i => Sum.elim x y (splitExtended n i))=
      Sum.elim (Fin.cons (y 0) x) (fun _ : Unit=>y 1) := by
  funext i
  cases i with
  | inl i => exact Fin.cases rfl (fun _=>rfl) i
  | inr i => rfl

def clauseSystem {n : Nat} (c : Clause (Fin (n+1)) R) : List (Sparse 2 (Fin n) R) :=
  (equationExpressions c).map (expand (splitExtended n))
def clauseDegree {n : Nat} (c : Clause (Fin (n+1)) R) : Nat := maxDegree (equationExpressions c)

theorem clauseSystem_bound {n : Nat} (c : Clause (Fin (n+1)) R) :
    ∀ s∈clauseSystem c, SparseBound s (clauseDegree c) := by
  intro s hs
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hs
  intro a ha
  exact (expand_bound (splitExtended n) p a ha).trans (degree_le_maxDegree _ p hp)

def eliminateClause {n : Nat} (c : Clause (Fin (n+1)) R) : TestTree (Fin n) R :=
  parametricFeasible (clauseDegree c) (clauseSystem c)

variable [DecidableEq K] [IsAlgClosed K]
/-- Existential elimination is exact even on the zero-pivot and vanishing-denominator loci. -/
theorem eliminateClause_correct {n : Nat} (f : R→+*K) (x : Fin n→K)
    (c : Clause (Fin (n+1)) R) :
    (eliminateClause c).Holds f x ↔ ∃ a : K, clauseHolds f (Fin.cons a x) c := by
  rw [eliminateClause,parametricFeasible_correct f x _ _ (clauseSystem_bound c)]
  simp only [clauseSystem,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  simp_rw [expand_eval,splitExtended_environment,equationExpressions_correct]
  constructor
  · rintro ⟨y,hz,hi⟩
    refine ⟨y 0,(clauseHolds_product f _ c).mpr ⟨hz,?_⟩⟩
    intro hg
    rw [hg,mul_zero] at hi
    exact zero_ne_one hi
  · rintro ⟨a,ha⟩
    obtain ⟨hz,hg⟩:=(clauseHolds_product f _ c).mp ha
    let g:=interpret f (Fin.cons a x) (exprProduct (nonzeroExpressions c))
    let y : Fin 2→K:=Fin.cases a (fun _=>g⁻¹)
    refine ⟨y,?_,?_⟩
    · exact hz
    · exact inv_mul_cancel₀ hg

def anyTree : List (TestTree σ R)→TestTree σ R
  | [] => .reject
  | t::ts => disj t (anyTree ts)

theorem anyTree_correct (f : R→+*K) (x : σ→K) (ts : List (TestTree σ R)) :
    (anyTree ts).Holds f x ↔ ∃ t∈ts, t.Holds f x := by
  induction ts with
  | nil => simp [anyTree,TestTree.Holds]
  | cons t ts ih => simp [anyTree,disj_correct,ih]

def eliminateOne {n : Nat} (T : TestTree (Fin (n+1)) R) : TestTree (Fin n) R :=
  anyTree ((clauses T).map eliminateClause)

theorem eliminateOne_correct {n : Nat} (f : R→+*K) (x : Fin n→K)
    (T : TestTree (Fin (n+1)) R) :
    (eliminateOne T).Holds f x ↔ ∃ a : K, T.Holds f (Fin.cons a x) := by
  rw [eliminateOne,anyTree_correct]
  simp only [List.mem_map,exists_exists_and_eq_and]
  simp_rw [eliminateClause_correct]
  constructor
  · rintro ⟨c,hc,a,ha⟩
    exact ⟨a,(clauses_correct f _ T).mp ⟨c,hc,ha⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨c,hc,ha⟩:=(clauses_correct f _ T).mpr ha
    exact ⟨c,hc,a,ha⟩

inductive Formula (R : Type*) : Nat→Type _ where
  | zero {n : Nat} (p : PolyExpr (Fin n) R) : Formula R n
  | falsum {n : Nat} : Formula R n
  | neg {n : Nat} (p : Formula R n) : Formula R n
  | disj {n : Nat} (p q : Formula R n) : Formula R n
  | ex {n : Nat} (p : Formula R (n+1)) : Formula R n

def Formula.Holds (f : R→+*K) : {n : Nat}→Formula R n→(Fin n→K)→Prop
  | _,.zero p,x => interpret f x p=0
  | _,.falsum,_ => False
  | _,.neg p,x => ¬p.Holds f x
  | _,.disj p q,x => p.Holds f x ∨ q.Holds f x
  | _,.ex p,x => ∃ a : K, p.Holds f (Fin.cons a x)

/-- Total recursive quantifier elimination; the output datatype has no quantifier constructor. -/
def qe : {n : Nat}→Formula R n→TestTree (Fin n) R
  | _,.zero p => .test p .accept .reject
  | _,.falsum => .reject
  | _,.neg p => negate (qe p)
  | _,.disj p q => disj (qe p) (qe q)
  | _,.ex p => eliminateOne (qe p)

/-- Universal correctness for every algebraically closed field and every coefficient specialization. -/
theorem qe_correct {n : Nat} (f : R→+*K) (φ : Formula R n) (x : Fin n→K) :
    (qe φ).Holds f x ↔ φ.Holds f x := by
  induction φ with
  | zero p => simp [qe,TestTree.Holds,Formula.Holds]
  | falsum => rfl
  | neg p ih => simp only [qe,negate_correct,Formula.Holds,ih]
  | disj p q ihp ihq => simp only [qe,disj_correct,Formula.Holds,ihp,ihq]
  | ex p ih =>
    rw [qe,eliminateOne_correct]
    exact exists_congr (fun a=>ih (Fin.cons a x))

/-- The explicit finite disjunction of equation/inequation clauses is equivalent to the input. -/
theorem qe_clauses_correct {n : Nat} (f : R→+*K) (φ : Formula R n) (x : Fin n→K) :
    (∃ c∈clauses (qe φ), clauseHolds f x c) ↔ φ.Holds f x :=
  (clauses_correct f x (qe φ)).trans (qe_correct f φ x)

end Mathproof.Problem18QuantifiedFormulaElimination20261001
end

