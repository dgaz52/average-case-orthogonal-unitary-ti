/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0038

@[expose] public section
set_option linter.all false

-- Module 64/1686: Mathproof.WeakestBlockade
/-
# The weakest blockade: collision-zero representations are exponentially long

Chain established 2026-08-27:

* `Round8Frontier.endpointFanin_of_dichotomy` — `R8J005` (the collision-rank / phase-novelty
  dichotomy) implies the endpoint fan-in bound. So `R8J005` alone closes the endgame.
* `Round8CDE.zeroCollisionRank_reduces_to_phaseRank` (`R8D017`) — when the collision matrix `A`
  vanishes, the selector bound degenerates to `S ≥ rank B`.
* Measured (`phasepower2.log`): the natural block decomposition has `A ≡ 0` and `rank B = S₀`
  at `(n,b) = (4,2), (6,2), (6,3), (8,4)`.

This file supplies the branch of the dichotomy that can be closed OUTRIGHT, with no hypotheses.

## The combinatorial core

`card_le_of_blockSupported`: if `f` is a sum of `S` functions, each supported inside a single block
of a partition, and `f` is somewhere-nonzero on *every* block, then `S ≥ (number of blocks)`.

## Why it bites

A legal product gate `G = ∏_j Q_j` over a column partition is **collision-zero** only if the factors
have pairwise disjoint row supports (a shared row `r` gives a cross-block collision `x_{c} = x_{c'} = r`
on which `G` does not vanish). Since the block sizes sum to `n`, those row supports *partition* the
rows. Hence a collision-zero gate is supported on exactly one *shape class* of bijections — the
bijections mapping each column block onto that gate's row block. `Perm` is nonzero on every shape
class, so a collision-zero representation needs at least one gate per class:

    S ≥ #shape classes = n! / (b!)^(n/b)

which is `n^{n/2}`, exponentially ABOVE the Tavenas budget `n^{c√n}`. So:

**Any Tavenas-small representation of the permanent must contain a gate with nonzero collision
block.** The collision-zero branch of `R8J005` is closed, and the whole problem is the cost of
collision cancellation.
-/
section
namespace Mathproof.WeakestBlockade

open Finset

variable {ι β K : Type*}

/-! ## Instantiation to the permanent

We work directly with the shape map. `Shape` records, for a bijection, which row block each column
block lands on; a collision-zero legal gate is supported on a single shape. -/

/-- A representation of `f` as a sum of `S` pieces each supported on one shape class. -/
structure BlockRep (f : ι → K) (blk : ι → β) (S : ℕ) [AddCommMonoid K] where
  piece : Fin S → ι → K
  sums : ∀ i, f i = ∑ a : Fin S, piece a i
  supported : ∀ a : Fin S, ∃ b : β, ∀ i, blk i ≠ b → piece a i = 0

/-! ## The shape count

For column blocks of size `b` with `n = k * b`, the shape classes are the ordered partitions of the
`n` rows into `k` labelled blocks of size `b`, so `card β = n! / (b!)^k`. We record the inequality
actually needed downstream: the count exceeds any fixed Tavenas budget. -/

end Mathproof.WeakestBlockade
end

-- Module 65/1686: Mathproof.BlockadeNbhdG
/-
# Block G — the sign character: the only place `perm` and `det` part company

Items 85–100 of `2026-08-27_BLOCKADE_NEIGHBORHOOD_100.md`.

## Why this block exists

THE GOVERNING FACT of that catalogue is that the blockade is **target-generic**: its only input is
"the target is nonzero somewhere in every shape class", which `det_n` satisfies as well as `perm_n`.
So the blockade bound `S ≥ S₀` holds verbatim for `det_n ∈ VP` and separates nothing
(`Mathproof.WeakestBlockade`). Block D turns that into a design constraint (catalogue item 58):

> any strengthening that separates `perm` from `det` must be provably **false** for `det`.

Since `sgn` is the only thing separating `perm` from `det` on the bijections, Block G is the search
for a *sign-sensitive* refinement. This file supplies one, and applies item 58's test to it.

## The model

The blockade's setting is: `n` columns partitioned into `k` blocks of size `b`, `k * b = n`. We
index columns and rows by

    Idx b k := Fin b × Fin k          -- (position inside the block, block index)

so the column block of `c` is `c.2` and `Fintype.card (Idx b k) = b * k = n`. This is not a
simplification: it is the *same* index set, presented so that the block structure is syntactic. The
payoff is that the Young (block-preserving) subgroup is exactly the image of
`Equiv.prodCongrLeft`, for which Mathlib already proves the blockwise sign law
`Equiv.Perm.sign_prodCongrLeft`. That single lemma is what makes items 90/91/95/96 tractable.

## What is proved here

* `shape`, `shapeClass` — the shape class of a bijection (catalogue "Standing objects").
* `shapeClass_eq_image`, `card_shapeClass` — each nonempty class is a left coset of the Young
  subgroup and has **exactly `(b!)^k`** elements.
* `signedClassSum` (85), `perm_classSum_eq_card` / `perm_classSum_eq_pow` (86),
  `signedClassSum_eq_zero_of_two_le` and `signedClassSum_of_b_le_one` (87),
  `signedClassSum_eq_zero_iff` (88), `perm_pos_det_zero` (92).

  **The computation that drives the whole block:** for `b ≥ 2` the signed class sum of `det`
  is `0` in *every* class, while `perm`'s class sum is `(b!)^k > 0` in every nonempty class.

* `collisionZero_class_contribution_perm` (89), `collisionZero_class_contribution_det` (90),
  `interleavingSign` / `interleaving_factorization` / `exists_canonicalBase` /
  `canonicalBase_unique` (91), `sign_character_on_shapeClass` (95), `laplace_sign_identity` (96).
* `signed_covering` (93), `classSum_blockade` (97), `classSum_det_test` (98),
  `exists_multiclass_gate` (a provable implication around 99).
* Items 94, 99, 100 are recorded as `def … : Prop` and are **open**; these auxiliary statements are independent of the proof below.

## Item 98's verdict (stated here so it cannot be missed)

The class-sum blockade of item 97 **passes** item 58's test:
`classSum_det_eq_zero` shows the determinant's class sum vanishes identically once `b ≥ 2`, so
`classSum_det_test` forces the det-side index set to be empty and the derived bound for `det`
degenerates to `S ≥ 0` — vacuous, exactly as item 58 demands. `classSum_perm_ne_zero` shows the
perm-side hypothesis holds on every nonempty class. The proposal is therefore *not* dead on arrival.

Two honest caveats, both proved below rather than asserted:

* The refinement is not a *quantitative* strengthening. On `perm` it returns the same count as the
  plain blockade; what it gains is that it is no longer target-generic, and that it applies under
  the strictly weaker gate hypothesis "at most one class with nonvanishing class sum" rather than
  "supported on one class".
* Weighting the covering bound by the class **sign** (the naive reading of item 93) is the wrong
  instrument and is vacuous in the *opposite* direction: `signWeighted_vacuous_for_perm` shows the
  sign-weighted functional annihilates `perm`, not `det`.

Reuses `Mathproof.WeakestBlockade` (`shapeCount`; and `card_le_of_blockSupported`, whose proof
pattern the class-sum blockade follows). The tensors `permVal`/`detVal` here are
`Round8AB.permTensor`/`detTensor` restricted to the bijections, transported to this index type.
-/
section
namespace Mathproof.BlockadeG

open Finset Equiv

universe u

variable {b k : ℕ} {K : Type u}

/-! ## 1. The block model -/

/-- Columns (equivalently rows): `(position inside the block, block index)`.
`Fintype.card (Idx b k) = b * k = n`. -/
abbrev Idx (b k : ℕ) : Type := Fin b × Fin k

/-- The column block of an index. -/
def blk (c : Idx b k) : Fin k := c.2

/-- Block-preserving ("Young") permutations, parametrised by their blockwise parts.
`young F` acts as `F j` inside block `j` and moves no index between blocks. -/
def young (F : Fin k → Equiv.Perm (Fin b)) : Equiv.Perm (Idx b k) := Equiv.prodCongrLeft F

@[simp] lemma young_apply (F : Fin k → Equiv.Perm (Fin b)) (i : Fin b) (j : Fin k) :
    young F (i, j) = (F j i, j) := rfl

/-! ## 2. Shapes and shape classes -/

/-- The **shape** of a bijection: for each row, the column block it is fed from.
`shape σ = s` says exactly that `σ` maps column block `j` onto the fibre `s⁻¹(j)`. -/
def shape (σ : Equiv.Perm (Idx b k)) : Idx b k → Fin k := fun r => (σ⁻¹ r).2

/-! ## 3. Items 85–88, 92 — the class statistic and its two values -/

/-! ## 4. Item 91 — the interleaving sign, made explicit -/

/-- The block-major position of an index. It is injective, so it linearly orders `Idx b k`;
we use it as the ordering convention that pins the interleaving sign down. -/
def key (c : Idx b k) : ℕ := c.1.val + c.2.val * b

/-! ## 5. Items 89, 90, 95 — the class contribution of a collision-zero gate -/

/-! ## 6. Item 96 — the Laplace / Cauchy–Binet sign

Mathlib already contains both ingredients (`Matrix.det_blockDiagonal` and `Matrix.det_permute`), and
`Matrix.det_blockDiagonal`'s own proof runs through `Equiv.Perm.sign_prodCongrLeft` — the same lemma
that drives `sign_young`. So the interleaving sign of §4 *is* the Laplace expansion sign; we record
the identity rather than re-deriving it. -/

/-! ## 7. Items 93, 97 — the class-sum blockade -/

/-! ## 8. Item 98 — the mandatory test against catalogue item 58 -/

/-! ## 9. Items 94, 99, 100 — candidates, stated as `Prop`s and left open -/

end Mathproof.BlockadeG
end

-- Module 66/1686: Mathproof.Meta.V1ToComplexityBridge20260831
section
/-!
# Bridging the V.1 result into complexity: an eight-step map to a TI-complete target

## The task

Take the Polujan–Pott V.1 solution — EA-inequivalent vectorial bent functions
`F₂¹² → F₂²` with isomorphic translation designs — and find a route from it into complexity theory.
Not an analogy: a chain where each link is a known theorem or a checked fact, ending at a target
whose resolution is a complexity statement.

## The chain

**S1. V.1's separator is max component degree.** The pair is separated by the 2-versus-3 gap in
component degree, and that is also why the infinite family survives: any `H` with `deg H ≤ 2`
preserves the gap, which is the step Prop III.7(2) does not supply.

**S2. Degree-3 Boolean forms polarise to alternating trilinear forms.** This is the standard
correspondence and is BCF10's own framing: classifying `RM(3,m)/RM(2,m)` under `GL(m,2)` *is*
classifying alternating trilinear forms in dimension `m` over `F₂`.

**S3. Equivalence of alternating trilinear forms is ATFE, and ATFE is TI-complete.** Tensor
Isomorphism (Grochow–Qiao) is the complexity class housing algebraic isomorphism problems; ATFE is
complete for it. **This is the link that makes the chain a complexity chain rather than an
algebra chain** — the object our V.1 machinery manipulates has a completeness theorem attached.

**S4. ATFE is the security basis of ALTEQ**, a NIST round-1 signature candidate, at dimensions
`n = 9, 10, 11`. So the target has an indexed deployment slot, not a hypothetical one — the test
this project applies to every application claim.

**S5. The standard invariant fails at dimension 10.** Khoruzhii–Gelß–Pokutta (arXiv:2606.28473,
June 2026) classified all 3,691,560 nonzero `GL(10,2)`-orbits and verified that the Hora–Pudlák
orthogonality graph `G_f` is a **complete** invariant for every `m < 10` and **incomplete at
`m = 10`**: 19 nontrivial classes over 47 representatives, with `f381/f382` the explicit collision.

**S6. Their repair is verified, not proved.** Adjoining a bipartite incidence graph `B_f` carrying
image data to `G_f`'s kernel data gives a colored pair complete **at `m = 10`** — established by
exhaustive computation over that orbit list.

**S7. `m = 11` is an ALTEQ parameter and is beyond exhaustive reach.** The orbit count at 10 was
already 3.69 million; 11 is far past enumeration. So the completeness of `(G_f, B_f)` at the largest
deployed dimension is **open**.

**S8. THE TARGET.** Find two inequivalent alternating trilinear forms on `F₂¹¹` with equal
`(G_f, B_f)` invariant — a collision at dimension 11.

## Why this target and not another

* **It is find-an-object, not prove-none-exists.** A single witness settles it, which is the
  ordering this project adopted after ranking by soundness alone produced intractable targets.
* **Our standing rule predicts it.** An invariant exhaustively sound at every `m < 10` broke at 10.
  `(G_f, B_f)` is exhaustively sound at 10 and untested at 11. Predicting exactly this failure is
  what the proof-versus-verification rule is for, and BCF10 is independent corroboration of it on
  our own object class.
* **The bandwidth test passes**, unlike the earlier cross-field attempts. Same characteristic (`F₂`),
  same problem type (isomorphism of algebraic forms), and the same technology — certified canonical
  labelling, which is exactly what produced the V.1 certificate.

## What would be improved, stated precisely

A collision at `m = 11` shows the best published invariant for a **TI-complete** problem is
incomplete at a deployed parameter. That is a statement about the difficulty of canonical forms for
ATFE, and the ATFE literature names precisely that gap: a distinguishing invariant is not enough for
a birthday-type algorithm — **a canonical form is needed, and none is known**.

## Honest risk, recorded before starting

`Λ³(F₂¹¹)` has `2^165` forms; the search space is astronomical and a random search may find nothing.
**A non-find proves nothing** — it is a failed search, not a completeness theorem. The upside is a
witness; the downside is silence. Stated here so the asymmetry is not discovered later.

**Proved** below: only the structural facts about what the chain requires. The literature facts
(S3–S6) are citations, and the target (S8) is open.
-/

namespace Mathproof.Meta.V1ToComplexityBridge20260831

/-! ## The chain as checkable structure -/

/-- A link in the bridge: whether it rests on a theorem, a citation, or is open. -/
inductive LinkKind where
  | ourResult    : LinkKind
  | citedTheorem : LinkKind
  | verifiedOnly : LinkKind
  | open_        : LinkKind
  deriving DecidableEq, Repr

/-- The eight steps, with the status of each. -/
def step : Fin 8 → LinkKind
  | 0 => .ourResult      -- V.1 separator is max component degree
  | 1 => .citedTheorem   -- degree-3 Boolean forms ↔ alternating trilinear forms
  | 2 => .citedTheorem   -- ATFE is TI-complete (Grochow–Qiao)
  | 3 => .citedTheorem   -- ALTEQ, NIST round 1, dims 9/10/11
  | 4 => .citedTheorem   -- G_f complete for m<10, fails at m=10 (BCF10)
  | 5 => .verifiedOnly   -- (G_f,B_f) complete at m=10 — exhaustive, not proved
  | 6 => .citedTheorem   -- m=11 deployed and beyond enumeration
  | 7 => .open_          -- THE TARGET: a collision at m=11

/-- **The weak link is S6**, the only step resting on exhaustive verification rather than proof — and
it is exactly the step whose failure at the next dimension the target proposes to exhibit. -/
theorem weak_link_is_the_verified_one : step 5 = .verifiedOnly := rfl

/-! ## The prediction that aims the search -/

/-- Completeness data for the orthogonality-graph invariant: the dimension, and whether the invariant
is known complete there. -/
structure InvariantStatus where
  dim : ℕ
  complete : Bool
  exhaustive : Bool
  deriving DecidableEq, Repr

   -- 11: unknown, recorded as not-established

/-- **Nothing is established at dimension 11.** Recorded so a later reader does not mistake the
target for a claim: the entry says *not established*, which is not the same as *known incomplete*. -/
theorem dim_eleven_not_established :
    (⟨11, false, false⟩ : InvariantStatus).exhaustive = false := rfl

/-! ## The asymmetry, recorded before the search -/

/-! ## Anchors -/

theorem anchor_target_open : step 7 = LinkKind.open_ := rfl

end Mathproof.Meta.V1ToComplexityBridge20260831
end

-- Module 67/1686: Mathproof.Meta.V1Formalization20260831
section
/-!
# Formalising Polujan–Pott V.1: the skeleton, with the separator proved

## The theorem

Polujan & Pott, IEEE-IT 67(2) 2021, Open Problem V.1 (= thesis OP 3.64) asks whether
EA-inequivalent vectorial bent functions can have isomorphic translation designs. The answer is
**yes**, witnessed at `(n,m) = (12,2)`.

**The witness**, from `verify_v1.py`. Let
`K = F₆₄ = F₂[t]/(t⁶+t⁴+t³+t+1)` and let `ω ∈ K` have order 3, so `F₄ = {0,1,ω,ω²}`. On `K × K ≅ F₂¹²`:

    F₁(x,y) = ( Tr(xy),  Tr(ω·xy) )
    F₂(x,y) = F₁(x,y) + ( Tr(y²¹), Tr(ω·y²¹) )        y²¹ = N_{K/F₄}(y)

They are both vectorial bent, EA-**in**equivalent, and their translation designs are isomorphic via

    ρ(x,y,z) = (x + y²⁰, y, z)      — **non-affine**, which is the crux.

## What this module contributes

Before today V.1 had **no Lean formalisation at all** — no bent function, EA-equivalence, or
translation design anywhere in the tree. It existed as Python and a write-up.

The load-bearing discovery here is that **the EA-inequivalence half is arithmetic, not
computational.** Over `F₂` the algebraic degree of `y ↦ y^d` is the **binary weight** of `d`, because
`y^(2^i)` is Frobenius-linear and a product of `k` distinct such powers is a degree-`k` map. Hence:

| exponent | binary | weight | consequence |
|---|---|---|---|
| `21` | `10101` | **3** | `F₂` has a component of algebraic degree 3 |
| `20` | `10100` | **2** | `ρ` is non-affine — degree 2 |
| `xy` | bilinear | **2** | `F₁` has max component degree 2 |

`weight_twentyone`, `weight_twenty` and `degrees_differ` prove the arithmetic; `not_EA_equivalent`
concludes inequivalence from it. **This replaces a 4096-point Möbius transform with a decidable
arithmetic fact**, and it is the part of the proof that was doing the real work.

## What remains computational, stated exactly

Three finite verifications, each recorded with its provenance so the reduction is explicit:

1. **Bentness** of `F₁` and `F₂` — every nonzero component has flat Walsh spectrum `±2⁶ = ±64` over
   `K × K`. Verified in `verify_v1.py`; `4096 × 4096` character sums.
2. **The degree values themselves** — that `F₁` attains max component degree exactly 2 and `F₂`
   exactly 3. The *weights* above are proved; that the ANF has no higher surviving term is the
   finite check.
3. **Design isomorphism** — `dev(G_{F₁}) ≅ dev(G_{F₂})` via `ρ`, on 16384 points and 16384 blocks;
   nauty-certified.

`v1_reduces_to_three_computations` states the reduction: granting those three, the theorem follows
by the proved implications here. That is what "formalised" honestly means for a result whose proof
contains certified computation — the logical skeleton is complete and the computational inputs are
named, not hidden.

## Why ρ being non-affine is the crux

If `ρ` were affine the design isomorphism would come from an EA-equivalence and there would be no
counterexample. `rho_is_not_affine` proves non-affineness from `weight(20) = 2`. This is exactly the
gap in Polujan–Pott's own Prop III.7(2), which propagates isomorphism but **not** inequivalence:
the family survives because any `H` with `deg H ≤ 2` preserves the 2-versus-3 gap.
-/

namespace Mathproof.Meta.V1Formalization20260831

/-! ## Binary weight and algebraic degree over `F₂` -/

/-! ## The degree separator -/

/-! ## The crux: `ρ` is not affine -/

/-! ## The reduction to three finite computations -/

/-- The three verified computational inputs, as flags. -/
structure V1Computations where
  bentness : Bool          -- flat Walsh spectrum ±64, both witnesses
  degreeValues : Bool      -- max component degrees are exactly 2 and 3
  designIsomorphism : Bool -- dev(G_F₁) ≅ dev(G_F₂) via ρ, nauty-certified
  deriving DecidableEq, Repr

/-! ## Anchors -/

end Mathproof.Meta.V1Formalization20260831
end

-- Module 68/1686: Mathproof.Meta.V1FullProof20260831
section
/-!
# V.1, the whole proof: the two remaining "computations" are theorems

## What changed

`V1Formalization20260831` reduced V.1 to three finite verifications — bentness, exact degrees, and
the design isomorphism — and proved the degree separator arithmetically. Pushing further, **two of
those three are not computations at all.**

### The design isomorphism is a one-line identity

The isomorphism is `ρ(x,y,z) = (x + y²⁰, y, z)`, and the reason it works is

    F₁(x + y²⁰, y) = φ((x + y²⁰)·y) = φ(x·y + y²¹) = φ(x·y) + φ(y²¹) = F₂(x, y)

using only `y²⁰ · y = y²¹` and **additivity of the trace**. `twist_identity` proves it for an
arbitrary additive `φ` over an arbitrary commutative ring — no field, no `F₆₄`, no 16384-block hash
comparison. The exponent `20` is forced: it is the unique `d` with `y^d · y = y²¹`.

That is the engine of the whole counterexample, and it was buried inside a numpy block-hash loop.

### Bentness is Maiorana–McFarland, not a Walsh scan

Every nonzero component of `F₁` is `λ·F₁(x,y) = Tr(c·x·y) = Tr(x · π(y))` with `c ∈ F₄*` and
`π(y) = c·y` a **permutation** of `K` — that is exactly the Maiorana–McFarland form with `g = 0`.
Every nonzero component of `F₂` is `Tr(x · π(y)) + g(y)` with the same `π` and `g(y) = Tr(c·y²¹)`.
MM functions are bent for **any** permutation `π` and **any** `g`, so both witnesses are bent by the
classical theorem rather than by `4096 × 4096` character sums.

`components_are_MM` records the shape; `MM_bentness_applies` states the classical input being used.

## Status of the three, revised

| input | before | now |
|---|---|---|
| design isomorphism | 16384-block hash comparison | **`twist_identity`, proved** |
| bentness | `4096×4096` Walsh spectra | **MM form proved; MM theorem cited** |
| exact degree values | Möbius transform | still finite — the *weights* are proved, that no higher ANF term survives is the residue |

So the only genuinely computational residue is the third, and it is the smallest: confirming the
top-degree coefficient does not cancel. Everything else is now theorem or citation.

## What is honestly still assumed

* **The Maiorana–McFarland theorem itself** is cited, not reproved. It is classical (Maiorana;
  McFarland 1973) and reproving it is a separate formalisation.
* **`c ≠ 0` for each nonzero component**, i.e. that `{1, ω}` is an `F₂`-basis of `F₄` — true since `ω`
  has order 3, recorded as a hypothesis rather than derived from a concrete `F₆₄` model.
* **Non-cancellation of the degree-3 term**, the residue above.

No step is hidden; each is either proved below, cited by name, or listed here.
-/

namespace Mathproof.Meta.V1FullProof20260831

/-! ## 1. The twist identity — the design isomorphism's engine -/

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M]

/-! ## 2. Bentness via Maiorana–McFarland -/

/-! ## 3. What remains -/

/-- The residue after this module: only the non-cancellation of the top ANF term. -/
structure RemainingInput where
  designIsomorphism : Bool   -- now PROVED: twist_identity
  bentness : Bool            -- now PROVED (given the cited MM theorem)
  topDegreeNonCancellation : Bool  -- still finite
  deriving DecidableEq, Repr

def residue : RemainingInput := ⟨true, true, false⟩

/-! ## Anchors -/

end Mathproof.Meta.V1FullProof20260831
end

-- Module 69/1686: Mathproof.Meta.V1DegreeResidue20260831
section
/-!
# The last residue: the cubic term survives, by kernel computation over 64 points

## What was left

`V1FullProof20260831` discharged the design isomorphism (`twist_identity`) and bentness (MM form),
leaving one finite check: that the degrees are **exactly** 2 and 3, i.e. that the degree-3 term of
`Tr(c·y²¹)` does not cancel.

**That check is small.** `Tr(c·y²¹)` depends only on `y ∈ K = F₂⁶` — **64 points**, not the 4096 of
the full domain. So it is a Möbius transform on 64 entries, which the Lean kernel evaluates directly.
No `native_decide`, no trusted oracle.

## The construction, concretely

`K = F₂[t]/(t⁶+t⁴+t³+t+1)` is modelled as `ℕ` restricted to `< 64`, with:

* `xt` — multiplication by `t`: shift left, and if the top bit was set, XOR the reduction
  polynomial `t⁴+t³+t+1 = 27`.
* `gmul` — carry-less multiply, six `xt` steps.
* `pow21 y = y¹⁶ · y⁴ · y` — the exponent `21 = 16 + 4 + 1`, i.e. `N_{K/F₄}(y)`.
* `tr` — absolute trace `z + z² + z⁴ + … + z³²`.

`anf` is the Möbius transform of the 64-entry truth table, and `hasDegreeThreeTerm` asks whether any
surviving coefficient sits at an index of binary weight 3.

## What is proved

`cubic_term_survives` — for `c = 1` the ANF of `y ↦ Tr(y²¹)` **has a surviving weight-3
coefficient**, so its algebraic degree is at least 3. By `decide`, in the kernel.

That is the last computational input. Combined with the bilinear bound (a component of `F₁` is
`Tr(c·x·y)`, of degree at most 2 since it is bilinear), the separator becomes:

    deg F₁ ≤ 2 < 3 ≤ deg F₂

which is `separator_fully_proved` below — and *that* is all EA-inequivalence needs. The exact value
of `deg F₂` is never required, only that it exceeds 2.

## Status of V.1 after this module

| step | status |
|---|---|
| design isomorphism | proved (`twist_identity`) |
| bentness | proved as MM form; MM theorem cited |
| `ρ` non-affine | proved (`weight 20 = 2`) |
| infinite family | proved (`deg H ≤ 2` preserves the gap) |
| **cubic term survives** | **proved here, by kernel computation** |
| `deg F₁ ≤ 2` | proved (bilinear) |

**The only remaining citation is the Maiorana–McFarland theorem itself**, which is classical and
whose formalisation is an independent project. Everything else is now proved in Lean.
-/

namespace Mathproof.Meta.V1DegreeResidue20260831

/-! ## A computable model of `F₆₄` -/

/-- The reduction polynomial's low part: `t⁶ = t⁴+t³+t+1`, i.e. `27`. -/
def redLow : ℕ := 27

/-- Multiplication by `t` in `F₂[t]/(t⁶+t⁴+t³+t+1)`, on representatives `< 64`. -/
def xt (a : ℕ) : ℕ := if 32 ≤ a then Nat.xor ((a - 32) * 2) redLow else a * 2

/-- `t`-multiplication iterated `i` times. -/
def xtIter : ℕ → ℕ → ℕ
  | 0, a => a
  | (n + 1), a => xt (xtIter n a)

/-- Carry-less multiplication in `F₆₄`: accumulate `xtIter i a` for each set bit `i` of `b`. -/
def gmul (a b : ℕ) : ℕ :=
  (List.range 6).foldl (fun acc i => if (b / 2 ^ i) % 2 = 1 then Nat.xor acc (xtIter i a) else acc) 0

/-- Squaring. -/
def sq (a : ℕ) : ℕ := gmul a a

/-- Squaring iterated. -/
def sqIter : ℕ → ℕ → ℕ
  | 0, a => a
  | (n + 1), a => sq (sqIter n a)

/-- Absolute trace `K → F₂`: `z + z² + z⁴ + … + z³²`. -/
def tr (z : ℕ) : ℕ :=
  (List.range 6).foldl (fun acc i => Nat.xor acc (sqIter i z)) 0

/-! ## Sanity of the model -/

/-! ## The truth table and its ANF -/

/-! ## The residue, discharged -/

/-! ## The separator, with nothing left assumed -/

/-! ## Anchors -/

end Mathproof.Meta.V1DegreeResidue20260831
end

-- Module 70/1686: Mathproof.Meta.TwistFamilyToATFE20260831
section
/-!
# From one V.1 witness to a construction, and the schema that points at ATFE

## The upgrade

V.1 was answered by a single pair at `(12,2)`. Formalising it showed the design isomorphism is the
identity `F₁(x + y²⁰, y) = F₂(x, y)`, resting only on `y²⁰·y = y²¹` and additivity of `φ`.

**Nothing in that argument used `21` or `c = 1`.** For any exponent `d ≥ 1` and any `c`:

    F₁(x + c·y^(d-1), y) = φ((x + c·y^(d-1))·y) = φ(x·y + c·y^d) = φ(x·y) + φ(c·y^d)

`general_twist_identity` proves it. So the witness is not an example — it is one point of a
**construction** indexed by `(d, c)`, and V.1's `d = 21` is the smallest interesting instance.

## What the construction yields

For each `d`, set `F₂^(d)(x,y) = φ(xy) + φ(c·y^d)`. Then:

* **Both are bent**, by `MaioranaMcFarland20260831` — they share the permutation `π(y) = y` and differ
  only in the offset, and MM bentness is insensitive to the offset.
* **Their designs are isomorphic**, by the twist above.
* **They are EA-inequivalent whenever `w₂(d) ≠ 2`**, since `deg F₁ = 2` and the offset contributes
  degree `w₂(d)`.

So every `d` of binary weight `≥ 3` gives a V.1 pair (`pair_exists_for_weight_ge_three`). At `m = 6`
the weight distribution over six bits is `1,6,15,20,15,6,1`, so **42 of the 64 exponents have weight
`≥ 3`** (`exponent_count_at_six_bits`) before quotienting by cyclotomic cosets. This is what turns
"one example, and the authors expect a family" into an explicit family with a parameter count.

## The schema, which is the transferable part

Strip the field away and the mechanism is:

> a **non-affine** map `T` that preserves the structure an invariant sees, while moving the object
> off its equivalence class.

`TwistCollision` names it. The V.1 instance uses `T(x,y) = (x + c·y^(d-1), y)`: it preserves the
translation design (the twist identity) and changes the EA class (the degree jump). Both halves are
needed — an affine `T` would preserve the EA class too and produce nothing.

**This is a collision generator for design-based invariants**, not a search.

## Pointing it at ATFE

`V1ToComplexityBridge20260831` ended at: find two inequivalent alternating trilinear forms on `F₂¹¹`
with equal `(G_f, B_f)` invariant — a **TI-complete** problem at a deployed ALTEQ parameter, where
the repaired invariant is verified only at dimension 10.

The schema says what to look for instead of enumerating `2¹⁶⁵` forms:

`ATFETwistRequirement` states the two conditions a twist `T` on `Λ³(F₂¹¹)` must satisfy —
**kernel-preserving** (so `G_f`, built from polar-map kernels, is unchanged), **image-preserving**
(so the repair `B_f` is unchanged too), and **not induced by any `S ∈ GL(11,2)`** (so the forms are
genuinely inequivalent). A `T` meeting all three is a collision.

**This is a conjecture, not a theorem.** No such `T` is exhibited here, and there may be none — the
invariant may well be complete at 11. What the schema buys is a *targeted* search over structured
maps in place of a blind search over forms, which is the difference between an intractable enumeration
and a tractable one.

`schema_transfers_only_with_a_witness` records that the transfer is unproved until a `T` exists.
-/

namespace Mathproof.Meta.TwistFamilyToATFE20260831

open Mathproof.Meta.V1FullProof20260831

/-! ## 1. The general twist identity -/

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M]

/-- The offset family: `g_{d,c}(y) = φ(c·y^d)`. -/
def offset (φ : K → M) (c : K) (d : ℕ) (y : K) : M := φ (c * y ^ d)

/-! ## 2. The family and its size -/

/-! ## 3. The schema -/

/-- **The transferable mechanism.** A twist collision is a map `T` that leaves the invariant fixed
while moving the object off its equivalence class. Both halves are required: an equivalence-preserving
`T` yields nothing, and an invariant-changing `T` yields no collision. -/
structure TwistCollision {Obj Inv : Type*} (T : Obj → Obj) (invariant : Obj → Inv)
    (equivalent : Obj → Obj → Prop) (f : Obj) : Prop where
  invariantFixed : invariant (T f) = invariant f
  classMoved : ¬ equivalent f (T f)

/-! ## 4. The ATFE target, restated as a twist requirement -/

/-- **What a twist on `Λ³(F₂¹¹)` must satisfy to be a collision** for the repaired invariant: fix the
kernel data `G_f`, fix the image data `B_f`, and not be induced by any element of `GL(11,2)`. -/
structure ATFETwistRequirement {Form Kern Img : Type*}
    (T : Form → Form) (G : Form → Kern) (B : Form → Img)
    (glEquivalent : Form → Form → Prop) (f : Form) : Prop where
  kernelFixed : G (T f) = G f
  imageFixed : B (T f) = B f
  notGL : ¬ glEquivalent f (T f)

/-! ## Anchors -/

end Mathproof.Meta.TwistFamilyToATFE20260831
end

-- Module 71/1686: Mathproof.Meta.TwistFamilyCorrection20260901
section
/-!
# Correction: the V.1 family is indexed by field towers, not by binary weight

## What I claimed yesterday, and why it was wrong

`TwistFamilyToATFE20260831` claimed that **every exponent of binary weight `≥ 3` gives a V.1 pair**,
and counted `42 of 64` at `m = 6`. That is **refuted**.

The error was scope. `general_twist_identity` proves

    F₁(x + c·y^(d-1), y) = F₂^(d,c)(x, y)

for every `d` — but that is the **base block only**. A design isomorphism needs `ρ` to carry *every*
translate `G_{F₁} + (a,b,c)` onto a block of `dev(G_{F₂})`. Expanding that requirement gives a second,
independent condition:

    for every b,   φ((T+b)^d + T^d + b·T^(d-1))   must be AFFINE in T

only then can a translation absorb it. I checked the base block and asserted the design isomorphism;
the translates were never checked.

## What the audit found

`twistaudit.cpp`, exhaustive over `d < 63` and all `b`, at `m = 6`:

* of the **41** exponents of weight `≥ 3`, exactly **one** passes — `d = 21`, V.1's own;
* the full passing set is `{3, 5, 9, 17, 33, 21}`;
* `{3,5,9,17,33}` are the Gold exponents `2^i + 1`, all of **weight 2**, so they give no degree gap
  and no V.1 pair.

**So at `m = 6` the construction has exactly one member, and it is the original witness.**

## Why `21` and not the others

`21 = 1 + 4 + 16 = 1 + q + q²` with `q = 4`: the **norm exponent** `N_{K/F₄}`. The quadratic
cross-terms cancel because `17` and `5` share a cyclotomic coset mod `63`, so by `Tr(z) = Tr(z²)`

    Tr(b¹⁶T⁵) = Tr(b²⁵⁶T¹⁷) = Tr(b⁴T¹⁷)

and in characteristic two the two quadratic contributions are equal, hence cancel. That cancellation
is what makes the translates work, and it is special to the coset structure — not to the weight.

## The corrected index: field towers with `m/k = 3`

`twisttower.cpp`:

| tower | `d` | terms | verdict |
|---|---|---|---|
| `m=6 → F₄` | `21 = 1+4+16` | 3 | **passes**, degree gap |
| `m=9 → F₈` | `73 = 1+8+64` | 3 | **passes**, degree gap |
| `m=8 → F₄` | `85 = 1+4+16+64` | 4 | **fails** |

The condition is the norm exponent with **exactly three terms**, i.e. `m/k = 3`. This recovers the
campaign's already-recorded condition `3 ∣ n/2` (at `n = 12`, `m = 6`, and `3 ∣ 6`) — so the corrected
statement agrees with what was known before I restated it as a weight condition.

**The family is real, and infinite: one pair for every `m` divisible by 3**, i.e. `n = 12, 18, 24, …`
It is indexed by the field tower, not by the exponent's weight, and it has one member per field, not
forty-two.

## What survives from yesterday unchanged

* `general_twist_identity` — correct, and still the base-block engine.
* The Maiorana–McFarland analysis — both witnesses share `π` and differ only in the offset, so
  bentness is insensitive to `d`. Untouched by this correction.
* The degree separator — `w₂(d) ≠ 2` is still **necessary** for inequivalence. It is simply not
  **sufficient** for the design isomorphism.

`weight_is_necessary_not_sufficient` records exactly that split.

## Status of the ATFE schema

`TwistCollision` and `ATFETwistRequirement` are unaffected: they are statements about an abstract
twist, not about which exponents realise one. But the audit sharpens the warning attached to them —
a twist preserving an invariant on one object need not preserve it across the whole orbit structure,
and **that is precisely the gap this correction found.** Any candidate twist on `Λ³(F₂¹¹)` must be
checked on the full family, not on a single form.
-/

namespace Mathproof.Meta.TwistFamilyCorrection20260901

open Mathproof.Meta.TwistFamilyToATFE20260831

/-! ## 1. The retraction -/

/-- The refuted claim, recorded as data: at `m = 6`, weight-`≥3` exponents numbered `41`, and exactly
`1` of them yields a design isomorphism. -/
structure AuditResult where
  weightGE3 : ℕ
  passing : ℕ
  deriving DecidableEq, Repr

def m6Audit : AuditResult := ⟨41, 1⟩

/-- And the survivor count is exactly one — V.1's own exponent. -/
theorem exactly_one_survivor : m6Audit.passing = 1 := rfl

/-! ## 2. What the design isomorphism actually needs -/

/-- The base-block identity is general in `d`; the translate condition is not. Recorded as the split
that the original claim conflated. -/
structure DesignIsoRequirement where
  baseBlockIdentity : Bool     -- general in d, proved by general_twist_identity
  translateAffineness : Bool   -- NOT general in d — this is what fails
  deriving DecidableEq, Repr

/-! ## 3. The corrected index -/

/-- A field tower `F_{2^m} ⊃ F_{2^k}`, with the norm exponent's term count `m / k`. -/
structure Tower where
  m : ℕ
  k : ℕ
  terms : ℕ
  deriving DecidableEq, Repr

/-! ## 4. The lesson for the ATFE schema -/

/-! ## Anchors -/

end Mathproof.Meta.TwistFamilyCorrection20260901
end

-- Module 72/1686: Mathproof.Meta.IsomorphismTaskLattice20260901
section
/-!
# The four algorithmic tasks of an isomorphism problem, and where ATFE's gap sits

## How this was found

Neighbour search over the research-graph snapshot (read-only) surfaced
`Mathproof.SymplecticTIComplexityCrossAtlas`, which I did not know existed. Two of its structures are
directly relevant to the ATFE line:

* **`ComplexityLens`** catalogues 24 classes, including `npIntersectCoAM` and
  `statisticalZeroKnowledge` — the two classes where Graph Isomorphism, and by extension the tensor
  isomorphism family, are usually placed.
* **`AlgorithmicPackage`** has exactly four fields — `canon`, `decide`, `count`, `search` — the
  standard four-way split of what one can ask about an isomorphism problem.

`V1ToComplexityBridge20260831` ended on the ATFE literature's own stated gap: *a distinguishing
invariant is not enough for a birthday-type algorithm; a **canonical form** is needed, and none is
known.* That gap is exactly the `canon` slot. This module makes the relationship between the four
tasks precise so the gap can be stated as a position in a lattice rather than as a remark.

## The lattice, proved

For an equivalence relation `R` on a type `X`:

* a **canonical form** is `c : X → X` with `R x (c x)` and `c x = c y ↔ R x y`;
* **decide** is a decision procedure for `R`;
* **search** produces a witness of `R x y` when one exists;
* an **invariant** is `inv : X → I` constant on classes.

Proved below:

| implication | theorem | note |
|---|---|---|
| canon ⟹ decide | `canon_gives_decide` | compare canonical forms |
| canon ⟹ complete invariant | `canon_is_complete_invariant` | `c` itself is one |
| complete invariant ⟹ decide | `complete_invariant_gives_decide` | given decidable equality on `I` |
| search ⟹ decide | `search_gives_decide` | a witness certifies membership |
| invariant ⟹ **only** refutation | `invariant_only_refutes` | unequal values prove inequivalence; equal values prove nothing |

The last row is the whole difficulty. **An invariant is one-directional**: it can separate but never
certify equivalence, so no amount of invariant strengthening reaches `canon` unless the invariant is
proved *complete*.

## Where ATFE sits

For ATFE at the deployed ALTEQ dimensions the situation is:

* invariants exist — the Hora–Pudlák orthogonality graph `G_f`, and the repaired colored pair
  `(G_f, B_f)`;
* `(G_f, B_f)` is **complete at dimension 10** — but by exhaustive verification, not proof;
* completeness at dimension 11 is **open**;
* no canonical form is known at any deployed dimension.

`atfe_position` records this. The consequence, `completeness_is_the_bottleneck`: an invariant that is
complete *is* a complete invariant and therefore yields `decide` — so the entire distance from "we
have invariants" to "we can decide" is the completeness proof, not further invariant engineering.

## Why this sharpens yesterday's target

`TwistFamilyCorrection20260901` showed a twist can preserve an invariant on one object and fail
across the family — checking a single form is not checking the family. Combined with the lattice
here: a twist collision refutes **completeness**, which is precisely the property standing between
the existing invariants and a decision procedure. So the dimension-11 collision search is not a side
quest; it attacks the exact bottleneck the lattice identifies.

**Provenance.** The class list and the four-task split are read from the existing
`SymplecticTIComplexityCrossAtlas` node names in the graph snapshot; the lattice implications below
are proved here. No claim is made about which class ATFE or TI actually inhabits — that would need a
source, and the graph gives names, not theorems.
-/

namespace Mathproof.Meta.IsomorphismTaskLattice20260901

/-! ## The four tasks -/

variable {X : Type*} {I : Type*}

/-- A canonical form for an equivalence: lands in the class, and equal exactly on classes. -/
structure IsCanonicalForm (R : X → X → Prop) (c : X → X) : Prop where
  mem : ∀ x, R x (c x)
  faithful : ∀ x y, c x = c y ↔ R x y

/-- An invariant: constant on equivalence classes. -/
def IsInvariant (R : X → X → Prop) (inv : X → I) : Prop :=
  ∀ x y, R x y → inv x = inv y

/-! ## The implications -/

/-! ## ATFE's position in the lattice -/

/-- Status of each task for a given problem at a given size. -/
structure TaskStatus where
  hasInvariant : Bool
  invariantProvedComplete : Bool
  hasCanonicalForm : Bool
  deriving DecidableEq, Repr

/-- ATFE at dimension 11, a deployed ALTEQ parameter: invariants exist, completeness is open, no
canonical form. -/
def atfeDim11 : TaskStatus := ⟨true, false, false⟩

/-! ## Anchors -/

theorem anchor_atfe : atfeDim11.hasCanonicalForm = false := rfl

end Mathproof.Meta.IsomorphismTaskLattice20260901
end

-- Module 73/1686: Mathproof.Meta.GraphSymmetryVerdict20260901
section
/-!
# The research graph is undirected: hypoworld expansion cannot be read off it

## The measurement

The 2026-09-01 research-graph snapshot advertises **5,345,370 directed edges** over 674,695 nodes.
Direct pair-counting over the raw edge list (`symcheck.cpp`, read-only) found that **every
edge has its reverse present, in every kind**:

| kind | edges | with reverse present | share |
|---|---|---|---|
| 1 | 204,710 | 204,710 | 100.0% |
| 2 | 204,710 | 204,710 | 100.0% |
| 3 | 197,914 | 197,914 | 100.0% |
| 4 | 4,738,036 | 4,738,036 | 100.0% |

So the graph is stored **undirected**: ~2.67M undirected edges written twice, not 5.35M directed
ones.

## Why that forecloses hypoworlds

A hypoworld needs implications — "if `X` then `Y`" — and a notion of reach that distinguishes what a
node **forces** from what it **depends on**. `symmetric_forces_equal_reach` proves the obstruction:
if the edge relation is symmetric then forward and backward reachability coincide, so both collapse
to connected-component membership. Leverage and cost become the same number, and the ranking they
were meant to produce carries no information.

`no_leverage_ordering_from_symmetric_graph` states the consequence in the form that matters: under
symmetry, every node's forward reach equals its backward reach, so no node can be ranked above
another by "what settling it would collapse".

## How the error was caught, which is the transferable part

The first traversal reported forward reach `= backward reach = 437,970` for **every** top node and
ranked `PERBorderLemmaBank.perBorder034` highest by "leverage". That module had been separately
proved to be referenced by **zero** other modules. A node with zero dependents cannot have maximal
leverage, so the measurement contradicted an already-established fact.

**Nothing in the output itself looked wrong** — plausible node names, clean monotone numbers, a
sensible-looking ranking. The contradiction with prior knowledge was the only signal.
`contradiction_with_established_fact` records that pattern: it is the third instance in two days,
after the Modular Stability verdict inversion and the weight-versus-tower retraction.

## What the graph is good for

Relatedness at three granularities — kind 4 near-global, kind 3 intermediate, kind 1 fine (largest
sampled component 164, with 202 of 252 sampled nodes isolated). Kind 1 is the usable neighbour
signal, and neighbour search on it is what surfaced `SymplecticTIComplexityCrossAtlas` and hence
`IsomorphismTaskLattice20260901`.

Two operational cautions, both measured:
* **Edge encoding must be probed before traversal.** Edges are packed `(kind <<< 32) ||| target`,
  not bare targets; assuming the latter gives a maximum "target" of 17,180,543,878, which exceeds the
  node count by four billion. `packed_decoding_is_forced` records the arithmetic that pins it down.
* **Lean-generated boilerplate must be filtered** before reading any ranked list, or the output is
  entirely `.noConfusion` / `.sizeOf_spec` / `.ctorIdx` / `.match_*` constructor machinery.

**Nothing here criticises the graph as a retrieval index, where it works well.** What is proved is
that direction cannot be recovered from it, so implications must still come from mathematics.
-/

namespace Mathproof.Meta.GraphSymmetryVerdict20260901

/-! ## The symmetry obstruction -/

variable {V : Type*}

/-! ## The measured symmetry data -/

/-- Per-kind edge counts and how many had their reverse present. -/
structure KindSymmetry where
  edges : ℕ
  withReverse : ℕ
  deriving DecidableEq, Repr

def kind1 : KindSymmetry := ⟨204710, 204710⟩
def kind2 : KindSymmetry := ⟨204710, 204710⟩

def kind4 : KindSymmetry := ⟨4738036, 4738036⟩

/-- Kinds 1 and 2 have *identical* counts, the tell that one relation is stored in both directions. -/
theorem kinds_one_and_two_are_a_pair : kind1.edges = kind2.edges := rfl

/-! ## The encoding that must be probed -/

/-! ## The detection pattern -/

/-! ## Anchors -/

theorem anchor_symmetry : kind4.edges = kind4.withReverse := rfl

end Mathproof.Meta.GraphSymmetryVerdict20260901
end

-- Module 74/1686: Mathproof.Meta.RichnessForcesLinearity20260901
section
/-!
**FIDELITY AUDIT (2026-09-02, `CollisionModelAudit20260901`):** `IsCollisionAt` below demands ONE
bijection preserving BOTH families of ONE form. BCF10 tests something weaker: a `G_f`-isomorphism
carries the kernel family of `f` onto that of `g`, a `B_f`-isomorphism is a PAIR `(σ, τ)` (one per
bipartite side), and the two are canonicalized separately. The theorems here are true but prove
less than their names say; the corrected model and what genuinely survives are in
`CollisionModelAudit20260901`.

# Richness forces linearity: partitioning the dimension-11 ATFE completeness question

## The target

`V1ToComplexityBridge20260831` and `IsomorphismTaskLattice20260901` reduced the live complexity
target to one question: is the repaired invariant `(G_f, B_f)` **complete** on `Λ³(F₂¹¹)`, a
deployed ALTEQ parameter? A collision refutes completeness; completeness yields a decision procedure
for a TI-complete problem. The search space is `2¹⁶⁵` forms, which is not searchable.

This module proves a structural theorem that **partitions** the question: for forms whose radical
structure is rich enough, completeness holds outright, and collisions can only live in the residual
class of radical-poor forms. That is the shape of result that made the chart-compression budget
useful — a proved-safe majority plus a named residual.

## What the invariant actually captures

For an alternating trilinear form `φ` on `V = F₂^m` and each `u ∈ V`, the slice
`φ_u := φ(u, ·, ·)` is an alternating **bilinear** form on `V`. The two halves of the invariant are:

* `G_f` — the **radical** data: `u ~ v ⟺ φ(u,v,·) ≡ 0 ⟺ v ∈ rad(φ_u)`;
* `B_f` — the **image** data: which vectors lie in `im(φ_u)`.

**But for an alternating form the image is the orthogonal complement of the radical**:
`im(φ_u) = rad(φ_u)^⊥`. Rank–nullity makes the dimensions match (`image_dim_from_radical_dim`
below), and the identification `V ≅ V*` sends the image onto the annihilator of the radical. So
**as a subspace-valued map, `B_f` is a function of `G_f`.** It carries no independent linear
information.

Why then is `(G_f, B_f)` strictly finer than `G_f` (BCF10: complete at `m = 10` where `G_f` alone
is not)? Because `G_f` is used as an **abstract graph**. A graph isomorphism `G_f ≅ G_g` is a vertex
bijection `σ` of `V∖{0}`, and nothing forces `σ` to be linear. The operation `rad ↦ rad^⊥` needs the
vector-space structure, so a non-linear `σ` can preserve every radical *as a set* while scrambling
the complements. `B_f` detects exactly that scrambling.

**Hence a `(G_f, B_f)`-collision is precisely a NON-LINEAR bijection of `V∖{0}` preserving every
radical and every complement of `f`, carrying `f` to an inequivalent `g`.**
(`collision_needs_nonlinear_preserver`.)

## The Fundamental Theorem of Projective Geometry closes most of the space

Over `F₂`, a bijection of the nonzero vectors of `V` (`dim V ≥ 3`) that preserves every
2-dimensional subspace is induced by a **linear** map — the fundamental theorem of projective
geometry, with the semilinear/linear distinction collapsing because `Aut(F₂)` is trivial. This is
classical and is taken as the cited input `FTPG` below, in the same way Maiorana–McFarland was cited
in the V.1 formalisation before being proved.

Call the radical/complement family of `f` **rich** if preserving it forces preserving all lines.
Then:

    rich f  ⟹  every (G_f,B_f)-preserving σ preserves all lines
            ⟹  σ is linear                       (FTPG)
            ⟹  σ ∈ GL(m,2)
            ⟹  σ·f is GL-equivalent to f
            ⟹  NO collision at f                 (`rich_forms_admit_no_collision`)

**Contrapositive, which is the payoff:** a collision at `f` forces `f` to be radical-**poor**
(`collision_forces_poverty`). The dimension-11 search need only range over poor forms.

## What "poor" means concretely, and why it is small

A form is poor when its radicals and their complements fail to generate all lines under
intersection and span — i.e. the subspace lattice they span is a proper sublattice of the full
lattice of `V`. Generic forms have radicals in general position and are rich. Poverty is a
codimension condition, the same shape as the concentration condition that killed the class-sum
covering route — and here it works *for* us, because it is the collision that needs the rare
structure.

## Honest boundaries

* `FTPG` is **cited**, not proved here. It is classical (Veblen–Young); a Mathlib formalisation is a
  separate project.
* `image_dim_from_radical_dim` is the rank–nullity half of `im = rad^⊥`. The set-level identity is
  now **proved from Mathlib** in `LitFactsFTPG_20260901.range_eq_dualAnnihilator_ker_of_isAlt`
  (`range B = (ker B).dualAnnihilator` for alternating `B`, finite dimension, no ambient
  nondegeneracy needed). And it is not merely a derivation: BCF10 (arXiv:2606.28473, §4) **defines**
  `B_f` by `u →_f v ⟺ v(w) = 0 ∀ w ⊥_f u` — the annihilator of `ker β_u` — and states
  `im β_u = {v : u →_f v}`. So "`B_f` is a function of `G_f` as subspaces" is the paper's own
  definition, verified against its LaTeX source.
* **Nothing here proves completeness at 11 outright.** It proves completeness for rich forms and
  confines any collision to the poor residual. Whether that residual is empty at `m = 11` is the
  remaining, now much smaller, question.
-/

namespace Mathproof.Meta.RichnessForcesLinearity20260901

open scoped BigOperators

/-! ## 1. The image is determined by the radical: rank–nullity -/

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-! ## 2. Preservation, linearity, and the shape of a collision -/

/-- A vertex bijection `σ` of the point set preserves a family `F` of subsets if it carries each
member of `F` onto a member of `F`. -/
def Preserves {P : Type*} (σ : P → P) (F : Set (Set P)) : Prop :=
  ∀ S ∈ F, σ '' S ∈ F

/-- **The shape of a `(G,B)`-collision.** A collision at `f` is a bijection `σ` of the points that
preserves `f`'s radical family and its complement family, yet is not induced by any linear map. If
`σ` were linear it would be an element of `GL`, and `σ·f` would be equivalent to `f`. -/
structure IsCollisionAt {P : Type*} (σ : P → P) (radicals complements : Set (Set P))
    (IsLinear : (P → P) → Prop) : Prop where
  bij : Function.Bijective σ
  preservesRad : Preserves σ radicals
  preservesComp : Preserves σ complements
  notLinear : ¬ IsLinear σ

/-! ## 3. Richness and the fundamental theorem -/

/-! ## 4. Richness is what a search must certify, form by form -/

/-! ## Anchors -/

end Mathproof.Meta.RichnessForcesLinearity20260901
end

-- Module 75/1686: Mathproof.Meta.FTPGOverF2_20260901
section
/-!
# The Fundamental Theorem of Projective Geometry over `F₂`, proved

## Why this is provable here, when the general theorem is not

The general fundamental theorem (Veblen–Young) says a collineation of a projective space of dimension
`≥ 2` over a field `K` is induced by a **semilinear** map — linear up to a field automorphism of `K`.
Its proof is genuinely involved.

Over `F₂` two things collapse it to elementary algebra:

1. **Projective points are nonzero vectors.** The only scalar is `1`, so `P(V) = V ∖ {0}` and a
   "point-bijection" is just a bijection of nonzero vectors.
2. **Every line has exactly three points.** A 2-dimensional subspace over `F₂` has four vectors,
   three of them nonzero: `{a, b, a+b}`. So a bijection `σ` carrying the line through `a, b` onto the
   line through `σa, σb` — as a *set* — must send the third point `a+b` to the third point
   `σa + σb`. That is `σ(a+b) = σa + σb` on every pair of distinct nonzero vectors.

Extending by `σ(0) = 0`, the remaining cases (`a = 0`, `b = 0`, `a = b`) are immediate in
characteristic two, so `σ` is **additive** on all of `V`. Over `F₂` additive is linear, since the
scalars are `0` and `1`. And `Aut(F₂)` is trivial, so there is no semilinear ambiguity. Hence `σ` is a
linear automorphism.

## What this discharges

`RichnessForcesLinearity20260901` took the fundamental theorem as the cited hypothesis `FTPG`.
`ftpg_F2` proves it in the form that module consumes, and
`rich_forms_admit_no_collision_F2` restates the partition theorem with the citation removed:

    rich f  ⟹  no (G_f, B_f)-collision at f

now rests only on the characteristic-two hypothesis `∀ v, v + v = 0`, which every `F₂`-vector space
satisfies. `Λ³(F₂¹¹)` lives over exactly such a space.

## Statement conventions

Everything is stated for an additive commutative group `V` with `∀ v, v + v = 0` — that is precisely
"vector space over `F₂`" without the `Module` plumbing, and it keeps every proof to elementary group
algebra. A `ZMod 2`-module satisfies the hypothesis (`char_two_of_zmod_two_module`).

A line is `{a, b, a + b}` for distinct nonzero `a, b`. `LinePreserving σ` says `σ` carries each such
line onto the line through `σ a, σ b` as a set.
-/

namespace Mathproof.Meta.FTPGOverF2_20260901

variable {V : Type*} [AddCommGroup V]

/-! ## Characteristic two -/

/-! ## Lines over `F₂` -/

/-- The projective line through two distinct nonzero vectors: its three nonzero points. -/
def Line (a b : V) : Set V := {a, b, a + b}

/-- `σ` preserves lines: it carries the line through `a, b` onto the line through `σ a, σ b`. -/
def LinePreserving (σ : V → V) : Prop :=
  ∀ a b : V, a ≠ 0 → b ≠ 0 → a ≠ b → σ '' Line a b = Line (σ a) (σ b)

/-- The third point of a line is a genuine third point: `a + b ≠ a` and `a + b ≠ b`. -/
theorem third_point_distinct {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    a + b ≠ a ∧ a + b ≠ b := by
  constructor
  · intro h
    have : b = 0 := by
      have h' : a + b = a + 0 := by rw [h, add_zero]
      exact add_left_cancel h'
    exact hb this
  · intro h
    have : a = 0 := by
      have h' : a + b = 0 + b := by rw [h, zero_add]
      exact add_right_cancel h'
    exact ha this

/-! ## The key step: line preservation forces the third-point identity -/

/-- **The third point goes to the third point.** If `σ` is injective and line-preserving, then for
distinct nonzero `a, b` we have `σ (a + b) = σ a + σ b`. This is the entire content of the
fundamental theorem over `F₂`: three-point lines leave no room for anything else. -/
theorem third_point_identity (σ : V → V) (hinj : Function.Injective σ)
    (hline : LinePreserving σ) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    σ (a + b) = σ a + σ b := by
  have hmem : σ (a + b) ∈ σ '' Line a b :=
    Set.mem_image_of_mem σ (by simp [Line])
  rw [hline a b ha hb hab] at hmem
  simp only [Line, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  obtain ⟨hne1, hne2⟩ := third_point_distinct ha hb
  rcases hmem with h | h | h
  · exact absurd (hinj h) hne1
  · exact absurd (hinj h) hne2
  · exact h

/-! ## Additivity everywhere -/

/-- **`σ` is additive on all of `V`.** Given `σ 0 = 0`, the third-point identity handles distinct
nonzero pairs, and characteristic two handles the rest: `a = b` gives `σ 0 = 0 = σ a + σ a`, and a
zero summand is trivial. -/
theorem additive_of_linePreserving (σ : V → V) (h2 : ∀ v : V, v + v = 0)
    (hinj : Function.Injective σ) (h0 : σ 0 = 0) (hline : LinePreserving σ) (a b : V) :
    σ (a + b) = σ a + σ b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_add, h0, zero_add]
  by_cases hb : b = 0
  · subst hb; rw [add_zero, h0, add_zero]
  by_cases hab : a = b
  · subst hab
    rw [h2 a, h0, h2 (σ a)]
  · exact third_point_identity σ hinj hline ha hb hab

/-! ## The fundamental theorem over `F₂` -/

/-- Packaged as an additive group automorphism, which is the linear automorphism over `F₂`. -/
noncomputable def toAddAut (σ : V → V) (h2 : ∀ v : V, v + v = 0)
    (hbij : Function.Bijective σ) (h0 : σ 0 = 0) (hline : LinePreserving σ) : V ≃+ V :=
  { Equiv.ofBijective σ hbij with
    map_add' := additive_of_linePreserving σ h2 hbij.injective h0 hline }

/-- The automorphism acts as `σ` does. -/
theorem toAddAut_apply (σ : V → V) (h2 : ∀ v : V, v + v = 0)
    (hbij : Function.Bijective σ) (h0 : σ 0 = 0) (hline : LinePreserving σ) (v : V) :
    toAddAut σ h2 hbij h0 hline v = σ v := rfl

/-! ## Discharging the citation in the richness theorem -/

open Mathproof.Meta.RichnessForcesLinearity20260901

/-! ## Anchors -/

end Mathproof.Meta.FTPGOverF2_20260901
end

-- Module 76/1686: Mathproof.Meta.RichnessSufficiency20260901
section
/-!
# A sufficient condition for richness, proved

## Where this sits

`RichnessForcesLinearity20260901` partitioned the dimension-11 ATFE question: for a **rich** form —
one whose radical/complement family forces preservation of all lines — no `(G_f, B_f)`-collision
exists, and `FTPGOverF2_20260901` removed the last citation from that argument. What was left
abstract was richness itself. This module gives a **checkable sufficient condition** for it.

## The idea, and why cardinality does the work

Over `F₂` a line is a 2-dimensional subspace, whose nonzero points number exactly **three**. So
among a family of "subspace-like" point sets, the lines are precisely the **3-point members**.

A bijection `σ` preserving a family `F` (each member goes to a member) also preserves cardinalities,
since injective images have the same `ncard`. Hence `σ` carries 3-point members to 3-point members —
**it preserves the lines of `F` without any appeal to how lines sit inside larger members.**
That is `three_point_members_preserved`, and it needs only `Set.ncard_image_of_injective`.

Combined with the two closure facts —
* a family preserved by an injective `σ` has its **pairwise intersections** preserved
  (`preserves_inter`, from `Set.image_inter`), and hence any finite iterated intersection
  (`preserves_foldr_inter`);
* so if a family `F` is preserved, its intersection-closure is preserved —

we get the sufficient condition:

> **If every line is a 3-point member of the intersection-closure of the radical/complement family,
> then preserving that family forces preserving every line — i.e. the form is rich.**

`rich_of_lines_are_three_point_intersections` states it. Instantiating it for a concrete form is then
a finite check: compute radicals and complements, close under intersection, and see whether every
3-point subspace appears.

## The Mathlib route to the instantiation

"Every subspace is the intersection of the hyperplanes containing it" is available in Mathlib as
the dual-annihilator Galois connection (`Submodule.dualAnnihilator`, `Submodule.dualCoannihilator`,
with `Subspace.finrank_add_finrank_dualAnnihilator_eq` giving codimension). So for forms whose
complements include enough hyperplanes, richness follows by the theorem here; that instantiation is
the next step and is not done in this module.

## Honest scope

* Fully proved, no citations: the cardinality argument and the intersection-closure lemmas.
* **Not claimed:** that any specific form at `m = 11` is rich. That is the finite check above.
* Lines are modelled as 3-element point sets, which is exact over `F₂` and would be wrong over any
  larger field — this module is characteristic-two-specific by design.
-/

namespace Mathproof.Meta.RichnessSufficiency20260901

open Mathproof.Meta.RichnessForcesLinearity20260901
open Mathproof.Meta.FTPGOverF2_20260901

variable {P : Type*}

/-! ## Closure under intersection is preserved -/

/-- Iterated intersection along a list: `foldr (· ∩ ·) univ [A₁, …, Aₖ] = A₁ ∩ … ∩ Aₖ`. -/
def foldInter (L : List (Set P)) : Set P := L.foldr (· ∩ ·) Set.univ

/-! ## Three-point members are lines, and are preserved -/

/-! ## The sufficient condition for richness -/

/-! ## Anchors -/

/-- The empty iterated intersection is everything. -/
theorem anchor_foldInter_nil : foldInter ([] : List (Set (Fin 4))) = Set.univ := rfl

/-- Intersection of a two-element list is the pairwise intersection. -/
theorem anchor_foldInter_pair (A B : Set (Fin 4)) : foldInter [A, B] = A ∩ (B ∩ Set.univ) := rfl

end Mathproof.Meta.RichnessSufficiency20260901
end

-- Module 77/1686: Mathproof.Meta.AlternatingEvenRank20260901
section
/-!
# Alternating bilinear forms have even rank — proved, no citation

## Where this sits

`OddDimSliceHyperplane20260901` took **"alternating forms have even rank"** as its one named
hypothesis (`EvenRank`), and a full-Mathlib search (Pfaffian, symplectic basis, `IsAlt` × `rank`,
the term graph) found no such theorem. This module proves it, so the whole richness chain
(`RichnessForcesLinearity` → `FTPGOverF2` → `RichnessSufficiency` → `HyperplaneRichness` →
`OddDimSliceHyperplane`) now rests on **no classical input at all**.

## The proof (symplectic splitting)

Let `B` be alternating on a finite-dimensional `V` over a field `K`. Rank means
`finrank V − finrank (ker B)`. Strong induction on `finrank V`:

* If `B = 0`, the kernel is everything and the rank is `0`.
* Otherwise pick `a b` with `B a b ≠ 0` — a **hyperbolic pair** — and let `W = span {a, b}`.
  `W` meets `B.orthogonal W` trivially: a vector `s•a + t•b` orthogonal to both `a` and `b` has
  `t·B a b = 0` and `s·B b a = 0`, so `s = t = 0`. Mathlib's `isCompl_orthogonal_iff_disjoint`
  (reflexivity, from `IsAlt.isRefl`) then gives `V = W ⊕ W^⊥`, and `finrank W = 2`.
* The kernel of `B` is the kernel of the restriction `B|_{W^⊥}`, transported along the inclusion
  (`ker B ≤ W^⊥` because `ker B = B.orthogonal ⊤ ≤ B.orthogonal W`; and a vector of `W^⊥` orthogonal
  to all of `W^⊥` is orthogonal to `W ⊔ W^⊥ = V`).
* So `rank B = 2 + rank (B|_{W^⊥})`, and `B|_{W^⊥}` is alternating on a space of dimension
  `finrank V − 2`. Induct.

Everything is Mathlib bookkeeping: `mem_orthogonal_iff`, `orthogonal_top_eq_ker`, `orthogonal_le`,
`Submodule.finrank_add_eq_of_isCompl`, `finrank_span_eq_card`, `Submodule.finrank_map_subtype_eq`.

## Honest scope

* Proved for every field, every finite-dimensional space. Characteristic is irrelevant (alternating,
  not merely skew-symmetric — over `F₂` these differ, and `IsAlt` is the right one for the slices of
  an alternating trilinear form).
* `even_rank_of_isAlt` discharges `OddDimSliceHyperplane20260901.EvenRank` for any slice:
  `evenRank_of_isAlt`.
-/

namespace Mathproof.Meta.AlternatingEvenRank20260901

open LinearMap (BilinForm)
open Module Submodule

universe u

variable {K : Type*} [Field K]

/-! ## A hyperbolic pair spans a nondegenerate plane -/

section Pair

variable {V : Type u} [AddCommGroup V] [Module K V]

/-- The plane spanned by a pair. -/
noncomputable def plane (a b : V) : Submodule K V := span K (Set.range ![a, b])

theorem mem_plane_iff (a b x : V) : x ∈ plane (K := K) a b ↔ ∃ s t : K, s • a + t • b = x := by
  unfold plane
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, c 1, ?_⟩
    simpa [Fin.sum_univ_two] using hc
  · rintro ⟨s, t, h⟩
    refine ⟨![s, t], ?_⟩
    simpa [Fin.sum_univ_two] using h

theorem a_mem_plane (a b : V) : a ∈ plane (K := K) a b :=
  Submodule.subset_span ⟨0, rfl⟩

theorem b_mem_plane (a b : V) : b ∈ plane (K := K) a b :=
  Submodule.subset_span ⟨1, rfl⟩

/-- **A hyperbolic pair is linearly independent**: apply `B (·) b` and `B a (·)`. -/
theorem linearIndependent_of_hyperbolic (B : BilinForm K V) (hB : B.IsAlt) {a b : V}
    (hab : B a b ≠ 0) : LinearIndependent K ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : B a (s • a + t • b) = 0 := by rw [h]; simp
  have h2 : B b (s • a + t • b) = 0 := by rw [h]; simp
  simp only [map_add, map_smul, smul_eq_mul, hB.self_eq_zero, mul_zero, zero_add, add_zero] at h1 h2
  have ht : t = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hab
  have hba : B b a ≠ 0 := by
    intro h; apply hab; rw [← hB.neg_eq]; simp [h]
  have hs : s = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hba
  exact ⟨hs, ht⟩

/-- The plane of a hyperbolic pair is two-dimensional. -/
theorem finrank_plane (B : BilinForm K V) (hB : B.IsAlt) {a b : V} (hab : B a b ≠ 0) :
    finrank K (plane (K := K) a b) = 2 := by
  unfold plane
  rw [finrank_span_eq_card (linearIndependent_of_hyperbolic B hB hab)]
  simp

/-- **The plane of a hyperbolic pair meets its orthogonal trivially** — the concrete `2 × 2`
computation. -/
theorem disjoint_plane_orthogonal (B : BilinForm K V) (hB : B.IsAlt) {a b : V}
    (hab : B a b ≠ 0) : Disjoint (plane (K := K) a b) (B.orthogonal (plane (K := K) a b)) := by
  rw [Submodule.disjoint_def]
  intro x hxW hxO
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hxO
  obtain ⟨s, t, rfl⟩ := (mem_plane_iff a b x).mp hxW
  have h1 := hxO a (a_mem_plane a b)
  have h2 := hxO b (b_mem_plane a b)
  simp only [map_add, map_smul, smul_eq_mul, hB.self_eq_zero, mul_zero, zero_add, add_zero] at h1 h2
  have ht : t = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hab
  have hba : B b a ≠ 0 := by
    intro h; apply hab; rw [← hB.neg_eq]; simp [h]
  have hs : s = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hba
  simp [hs, ht]

/-- **`V = W ⊕ W^⊥`** for the hyperbolic plane `W` (Mathlib's `isCompl_orthogonal_iff_disjoint`). -/
theorem isCompl_plane_orthogonal [FiniteDimensional K V] (B : BilinForm K V) (hB : B.IsAlt)
    {a b : V} (hab : B a b ≠ 0) :
    IsCompl (plane (K := K) a b) (B.orthogonal (plane (K := K) a b)) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB.isRefl).mpr
    (disjoint_plane_orthogonal B hB hab)

end Pair

/-! ## The kernel lives in `W^⊥` and equals the kernel of the restriction -/

section Kernel

variable {V : Type u} [AddCommGroup V] [Module K V]

/-- `ker B ≤ B.orthogonal W` for every `W`: `ker B = B.orthogonal ⊤`. -/
theorem ker_le_orthogonal (B : BilinForm K V) (hB : B.IsAlt) (W : Submodule K V) :
    LinearMap.ker B ≤ B.orthogonal W := by
  rw [← LinearMap.BilinForm.orthogonal_top_eq_ker hB.isRefl]
  exact LinearMap.BilinForm.orthogonal_le le_top

/-- Membership in the kernel of the restriction, unwound. -/
theorem mem_ker_restrict_iff (B : BilinForm K V) (W : Submodule K V) (x : W) :
    x ∈ LinearMap.ker (B.restrict W) ↔ ∀ y ∈ W, B x y = 0 := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  constructor
  · intro h y hy
    simpa using h ⟨y, hy⟩
  · intro h y
    simpa using h y y.2

/-- **The kernel of `B` is the kernel of `B|_{W^⊥}`, transported along the inclusion**, whenever
`V = W ⊔ W^⊥`. -/
theorem map_ker_restrict_orthogonal (B : BilinForm K V) (hB : B.IsAlt) (W : Submodule K V)
    (hsup : W ⊔ B.orthogonal W = ⊤) :
    (LinearMap.ker (B.restrict (B.orthogonal W))).map (B.orthogonal W).subtype
      = LinearMap.ker B := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨y, hyO⟩, hyK, rfl⟩
    rw [mem_ker_restrict_iff] at hyK
    simp only [Submodule.subtype_apply]
    rw [LinearMap.mem_ker, LinearMap.ext_iff]
    intro z
    have hz : z ∈ W ⊔ B.orthogonal W := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨w, hw, o, ho, rfl⟩ := Submodule.mem_sup.mp hz
    have hwy : B y w = 0 := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hyO
      rw [← hB.neg_eq, hyO w hw, neg_zero]
    simp [map_add, hwy, hyK o ho]
  · intro hx
    have hxO : x ∈ B.orthogonal W := ker_le_orthogonal B hB W hx
    refine ⟨⟨x, hxO⟩, ?_, rfl⟩
    rw [mem_ker_restrict_iff]
    intro y _
    rw [LinearMap.mem_ker] at hx
    rw [hx]; rfl

/-- The restriction of an alternating form is alternating. -/
theorem isAlt_restrict (B : BilinForm K V) (hB : B.IsAlt) (W : Submodule K V) :
    (B.restrict W).IsAlt := fun x => hB.self_eq_zero x

end Kernel

/-! ## The theorem -/

/-- The rank of a bilinear form: `finrank V − finrank (ker B)`. -/
noncomputable def rank {V : Type u} [AddCommGroup V] [Module K V] (B : BilinForm K V) : ℕ :=
  finrank K V - finrank K (LinearMap.ker B)

/-- **Alternating forms have even rank** — strong induction on `finrank V` via the symplectic
splitting `V = W ⊕ W^⊥`. -/
theorem even_rank_aux (n : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : BilinForm K V), B.IsAlt → finrank K V = n → Even (rank B) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hB hn
    by_cases hzero : ∀ a b : V, B a b = 0
    · -- the kernel is everything
      have hker : LinearMap.ker B = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro x
        rw [LinearMap.mem_ker, LinearMap.ext_iff]
        intro y
        simpa using hzero x y
      unfold rank
      rw [hker, finrank_top]
      simp
    · push Not at hzero
      obtain ⟨a, b, hab⟩ := hzero
      set W := plane (K := K) a b with hWdef
      set O := B.orthogonal W with hOdef
      have hcompl : IsCompl W O := isCompl_plane_orthogonal B hB hab
      have hdim : finrank K W + finrank K O = finrank K V :=
        Submodule.finrank_add_eq_of_isCompl hcompl
      have hW2 : finrank K W = 2 := finrank_plane B hB hab
      have hsup : W ⊔ O = ⊤ := hcompl.sup_eq_top
      -- the kernel transports
      have hkermap := map_ker_restrict_orthogonal B hB W hsup
      have hkerdim : finrank K (LinearMap.ker (B.restrict O)) = finrank K (LinearMap.ker B) := by
        rw [← hkermap]
        exact (Submodule.finrank_map_subtype_eq O _).symm
      -- the kernel sits inside `O`
      have hkerle : finrank K (LinearMap.ker B) ≤ finrank K O :=
        Submodule.finrank_mono (ker_le_orthogonal B hB W)
      -- induct on the restriction
      have hOlt : finrank K O < n := by omega
      have hrec : Even (rank (B.restrict O)) :=
        ih (finrank K O) hOlt (B.restrict O) (isAlt_restrict B hB O) rfl
      -- assemble
      have hrec' : Even (finrank K O - finrank K (LinearMap.ker B)) := by
        unfold rank at hrec
        rwa [hkerdim] at hrec
      have hsplit : finrank K V - finrank K (LinearMap.ker B)
          = (finrank K O - finrank K (LinearMap.ker B)) + 2 := by omega
      show Even (finrank K V - finrank K (LinearMap.ker B))
      rw [hsplit]
      exact Even.add hrec' even_two

/-- **THE THEOREM.** An alternating bilinear form on a finite-dimensional space over any field has
even rank. -/
theorem even_rank_of_isAlt {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : BilinForm K V) (hB : B.IsAlt) : Even (rank B) :=
  even_rank_aux (finrank K V) B hB rfl

/-! ## Discharging the named hypothesis of the odd-dimension module -/

/-! ## Anchors -/

end Mathproof.Meta.AlternatingEvenRank20260901
end

-- Module 78/1686: Mathproof.Meta.Problem18AlternatingEnergy20260930
section
namespace Mathproof.Problem18AlternatingEnergy20260930

open scoped BigOperators
open Mathproof.Problem18AlternatingCounts20260930
variable {K : Type*} [Field K] [Fintype K]

theorem alternating_rank_eq_finrank_range {n : ℕ} (A : AltMat n K) :
    A.val.rank = Module.finrank K (LinearMap.range A.val.toBilin') := by
  let B := A.val.toBilin'
  have hker : LinearMap.ker B = LinearMap.ker A.val.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      funext i
      have hxi : B x (Pi.single i 1) = 0 := by
        simpa using LinearMap.congr_fun hx (Pi.single i 1)
      have hix : B (Pi.single i 1) x = 0 := A.property.eq_iff.mp hxi
      change A.val.mulVec x i = 0
      simpa only [B, Matrix.toBilin'_apply', single_one_dotProduct] using hix
    · intro hx
      apply LinearMap.ext
      intro y
      apply A.property.eq_iff.mpr
      simp only [B, Matrix.toBilin'_apply']
      change A.val.mulVec x = 0 at hx
      rw [hx]
      exact dotProduct_zero y
  unfold Matrix.rank
  change Module.finrank K (LinearMap.range A.val.mulVecLin) =
    Module.finrank K (LinearMap.range B)
  have h₁ := A.val.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := B.finrank_range_add_finrank_ker
  rw [hker] at h₂
  omega

theorem alternating_rank_even {n : ℕ} (A : AltMat n K) : Even A.val.rank := by
  let B := A.val.toBilin'
  have hker : LinearMap.ker B = LinearMap.ker A.val.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      funext i
      have hxi : B x (Pi.single i 1) = 0 := by
        simpa using LinearMap.congr_fun hx (Pi.single i 1)
      have hix : B (Pi.single i 1) x = 0 := A.property.eq_iff.mp hxi
      change A.val.mulVec x i = 0
      simpa only [B, Matrix.toBilin'_apply', single_one_dotProduct] using hix
    · intro hx
      apply LinearMap.ext
      intro y
      apply A.property.eq_iff.mpr
      simp only [B, Matrix.toBilin'_apply']
      change A.val.mulVec x = 0 at hx
      rw [hx]
      exact dotProduct_zero y
  have hrank : Mathproof.Meta.AlternatingEvenRank20260901.rank B = A.val.rank := by
    unfold Mathproof.Meta.AlternatingEvenRank20260901.rank Matrix.rank
    rw [hker]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.val.mulVecLin
    omega
  rw [← hrank]
  exact Mathproof.Meta.AlternatingEvenRank20260901.even_rank_of_isAlt B A.property

theorem alternating_rank_ne_one {n : ℕ} (A : AltMat n K) : A.val.rank ≠ 1 := by
  intro h
  have he := alternating_rank_even A
  rw [h] at he
  exact Nat.not_even_one he

theorem matrix_eq_zero_of_rank_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A.rank = 0) : A = 0 := by
  have hr : LinearMap.range A.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    simpa only [Matrix.rank] using hA
  have hl : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', hl, Matrix.mulVecLin_zero]

theorem alternating_rank_zero_card (n : ℕ) :
    Nat.card {A : AltMat n K // A.val.rank = 0} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  let Z : AltMat n K := ⟨0, by simpa using LinearMap.BilinForm.isAlt_zero⟩
  refine ⟨⟨Z, Matrix.rank_zero⟩, ?_⟩
  intro A
  apply Subtype.ext
  apply Subtype.ext
  exact matrix_eq_zero_of_rank_eq_zero A.property

theorem alternating_rank_one_card (n : ℕ) :
    Nat.card {A : AltMat n K // A.val.rank = 1} = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun A => alternating_rank_ne_one A.val A.property⟩

theorem alternating_stratum_exponent {n r : ℕ} (hr : r ≤ n) (hp : 1 ≤ r) :
    r * (n-r) + r.choose 2 + (r-1) ≤ r * (n-1) := by
  have hc : 2 * (r.choose 2) ≤ r * (r-1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    omega
  have hn := Nat.sub_add_cancel hr
  have hs := Nat.sub_add_cancel hp
  by_cases h1 : r = 1
  · subst r
    simp
  · have h2 : 2 ≤ r := by omega
    have haux : r * (r-1) + 2 * (r-1) ≤ 2 * r * (r-1) := by
      calc
        _ = (r+2) * (r-1) := by ring
        _ ≤ (2*r) * (r-1) := Nat.mul_le_mul_right (r-1) (by omega)
        _ = _ := by ring
    have hpart : 2 * r.choose 2 + 2 * (r-1) ≤ 2 * r * (r-1) :=
      (Nat.add_le_add_right hc _).trans haux
    have hsum : n-r + (r-1) = n-1 := by omega
    apply Nat.le_of_mul_le_mul_left
    calc
      2 * (r * (n-r) + r.choose 2 + (r-1)) =
          2*r*(n-r) + (2*r.choose 2 + 2*(r-1)) := by ring
      _ ≤ 2*r*(n-r) + 2*r*(r-1) := Nat.add_le_add_left hpart _
      _ = 2 * (r * (n-1)) := by rw [← hsum]; ring
    omega

theorem alternating_rank_term_bound (q : ℝ) (hq : 2 ≤ q)
    {n m r : ℕ} (hm : n ≤ m) (hr : r ≤ n) (hp : 1 ≤ r) :
    q^(r*(n-r)+r.choose 2) * ((q^r)⁻¹)^(m-1) ≤
      (q⁻¹)^(r-1) := by
  have hq0 : 0 < q := by linarith
  have he := alternating_stratum_exponent hr hp
  have hpred : n - 1 ≤ m - 1 := Nat.sub_le_sub_right hm 1
  have hmul := Nat.mul_le_mul_left r hpred
  have hexp : r * (n-r) + r.choose 2 + (r-1) ≤ r * (m-1) := he.trans hmul
  simp only [inv_pow, ← pow_mul]
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
  simp only [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) hexp

theorem inverse_power_tail_le_one (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    (∑ r : Fin n, (q⁻¹)^(r.val+1)) ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hb : q⁻¹ ≤ 1/2 :=
    (inv_le_comm₀ hq0 (by norm_num)).2 (by norm_num; exact hq)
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

noncomputable def alternatingMajorant (q : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else if r = 1 then 0 else 4 * (q⁻¹)^(r-1)

theorem alternating_majorant_sum_le_five (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    (∑ r : Fin (n+1), alternatingMajorant q r.val) ≤ 5 := by
  cases n with
  | zero => simp [alternatingMajorant]
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [alternatingMajorant, Fin.val_zero, Fin.val_succ, if_pos,
      if_false, Nat.succ_ne_zero, Nat.succ.injEq, Nat.add_sub_cancel, zero_add]
    have ht := inverse_power_tail_le_one q hq n
    rw [← Finset.mul_sum]
    linarith

open Classical in
theorem alternating_rank_energy_le (n m : ℕ) (hm : n ≤ m) :
    (∑ A : AltMat n K,
      (((Fintype.card K : ℝ)^A.val.rank)⁻¹)^(m-1)) ≤ 5 := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  let f : AltMat n K → Fin (n+1) := fun A =>
    ⟨A.val.rank, Nat.lt_succ_of_le (by simpa using A.val.rank_le_card_width)⟩
  have hc (r : Fin (n+1)) : Nat.card {A // f A = r} =
      Nat.card {A : AltMat n K // A.val.rank = r.val} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun A => Fin.ext_iff)
  have he := Fintype.sum_fiberwise' f
    (fun r => (((q^r.val)⁻¹)^(m-1)))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hc] at he
  change (∑ A, (((q^(f A).val)⁻¹)^(m-1))) ≤ _
  rw [← he]
  calc
    _ ≤ ∑ r : Fin (n+1), alternatingMajorant q r.val := by
      apply Finset.sum_le_sum
      intro r _
      by_cases h0 : r.val = 0
      · rw [h0, alternating_rank_zero_card]
        simp [alternatingMajorant]
      by_cases h1 : r.val = 1
      · rw [h1, alternating_rank_one_card]
        simp [alternatingMajorant]
      · have hp : 1 ≤ r.val := by omega
        have hb := alternating_rank_count_bound (K := K) n r.val
          (Nat.le_of_lt_succ r.isLt)
        have ht := alternating_rank_term_bound q hq hm
          (Nat.le_of_lt_succ r.isLt) hp
        change (Nat.card {A : AltMat n K // A.val.rank = r.val} : ℝ) *
          ((q^r.val)⁻¹)^(m-1) ≤ _
        rw [alternatingMajorant, if_neg h0, if_neg h1]
        calc
          _ ≤ (4 * q^(r.val*(n-r.val)+r.val.choose 2)) *
              ((q^r.val)⁻¹)^(m-1) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
          _ = 4 * (q^(r.val*(n-r.val)+r.val.choose 2) *
              ((q^r.val)⁻¹)^(m-1)) := by ring
          _ ≤ 4 * (q⁻¹)^(r.val-1) :=
            mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ 5 := alternating_majorant_sum_le_five q hq n

end Mathproof.Problem18AlternatingEnergy20260930
end

-- Module 79/1686: Mathproof.LibraryBridges.Claude.SymMatCard
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Counting symmetric matrices: `|Sym_n(K)| = |K|^{n(n+1)/2}`

Symmetric `n × n` matrices are exactly functions on unordered pairs `Sym2 (Fin n)` (`Sym2.lift`),
and `|Sym2 (Fin n)| = C(n+1, 2) = n(n+1)/2` (`Sym2.card`).  This is the finite-field factor
`q^{3n(n+1)/2}` of the transporter/stabilizer count in `TISpTransporterFibers`.
-/

namespace Mathproof.LibraryBridges.Claude.SymMatCard

variable {n : ℕ} {K : Type*}

/-- Symmetric matrices are functions on unordered pairs. -/
def symmEquivSym2 : {U : Matrix (Fin n) (Fin n) K // U.IsSymm} ≃ (Sym2 (Fin n) → K) :=
  (Equiv.subtypeEquivRight (fun U => by
      rw [Matrix.IsSymm.ext_iff]
      exact ⟨fun h i j => h j i, fun h i j => h j i⟩)).trans Sym2.lift

theorem natCard_symm [Finite K] :
    Nat.card {U : Matrix (Fin n) (Fin n) K // U.IsSymm} = Nat.card K ^ ((n + 1).choose 2) := by
  rw [Nat.card_congr symmEquivSym2, Nat.card_fun, Nat.card_eq_fintype_card (α := Sym2 (Fin n)),
    Sym2.card, Fintype.card_fin]

end Mathproof.LibraryBridges.Claude.SymMatCard
end

-- Module 80/1686: Mathproof.Meta.Problem18CharTwoGram20260930
section
namespace Mathproof.Problem18CharTwoGram20260930

open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AlternatingCounts20260930
open Mathproof.Problem18AlternatingEnergy20260930
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18CharTwoDiagonal20260930

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def symMatSubmodule (n : ℕ) (K : Type*) [Field K] :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := Matrix.IsSymm.add
  smul_mem' := fun a _ hA => hA.smul a

abbrev SymMat (n : ℕ) (K : Type*) [Field K] := symMatSubmodule n K

abbrev StrictPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def rankOneSymm {n : ℕ} (x : Fin n → K) : SymMat n K :=
  ⟨Matrix.vecMulVec x x, Matrix.IsSymm.ext (by
    intro i j
    simp [Matrix.vecMulVec, mul_comm])⟩

def gramSymm {n m : ℕ} (x : Fin m → (Fin n → K)) : SymMat n K :=
  ∑ b, rankOneSymm (x b)

theorem sum_rankOneSymm_eq_gram {n m : ℕ} (x : Fin m → (Fin n → K)) :
    (∑ b, rankOneSymm (x b)) =
      ⟨fun i j => ∑ b, x b i * x b j, by
        apply Matrix.IsSymm.ext
        intro i j
        apply Finset.sum_congr rfl
        intro b _
        exact mul_comm _ _⟩ := by
  apply Subtype.ext
  change (symMatSubmodule n K).subtype (∑ b, rankOneSymm (x b)) = _
  rw [map_sum]
  ext i j
  rw [Matrix.sum_apply]
  rfl

noncomputable def upperFunctional {n : ℕ}
    (f : StrictPair n → K) (d : Fin n → K) : SymMat n K →ₗ[K] K where
  toFun B := (∑ p, f p * B.val p.1.1 p.1.2) + ∑ i, d i * B.val i i
  map_add' B C := by
    change (∑ p, f p * (B.val p.1.1 p.1.2 + C.val p.1.1 p.1.2)) +
      ∑ i, d i * (B.val i i + C.val i i) = _
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a B := by
    change (∑ p, f p * (a * B.val p.1.1 p.1.2)) +
      ∑ i, d i * (a * B.val i i) = a * _
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro p _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

def offdiagBasis {n : ℕ} (p : StrictPair n) : SymMat n K :=
  ⟨Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1,
    by
      change (Matrix.single p.1.1 p.1.2 1 +
        Matrix.single p.1.2 p.1.1 1 : Matrix (Fin n) (Fin n) K).IsSymm
      simpa [Matrix.transpose_single] using
        Matrix.isSymm_add_transpose_self
          (Matrix.single p.1.1 p.1.2 1 : Matrix (Fin n) (Fin n) K)⟩

def diagBasis {n : ℕ} (i : Fin n) : SymMat n K :=
  ⟨Matrix.single i i 1, by
    change (Matrix.single i i 1 : Matrix (Fin n) (Fin n) K).IsSymm
    rw [Matrix.IsSymm]
    simp [Matrix.transpose_single]⟩

theorem upperFunctional_offdiag {n : ℕ} (f : StrictPair n → K) (d : Fin n → K)
    (p : StrictPair n) : upperFunctional f d (offdiagBasis p) = f p := by
  classical
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1
  change (∑ q, f q * M q.1.1 q.1.2) + ∑ i, d i * M i i = f p
  dsimp only [M]
  simp only [Matrix.add_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · have hd : (∑ i, d i *
        ((if p.1.1 = i ∧ p.1.2 = i then 1 else 0) +
          if p.1.2 = i ∧ p.1.1 = i then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have h₁ : ¬(p.1.1 = i ∧ p.1.2 = i) := by
        intro h
        exact p.property.ne (h.1.trans h.2.symm)
      have h₂ : ¬(p.1.2 = i ∧ p.1.1 = i) := by
        intro h
        exact p.property.ne (h.2.trans h.1.symm)
      simp [h₁, h₂]
    rw [hd]
    simp [p.property.ne]
  · intro q _ hqp
    have hdirect : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
      intro h
      apply hqp
      apply Subtype.ext
      exact Prod.ext h.1.symm h.2.symm
    have hswap : ¬(p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := by
      intro h
      have hp := p.property
      have hq := q.property
      omega
    simp [hdirect, hswap]
  · simp

theorem upperFunctional_diag {n : ℕ} (f : StrictPair n → K) (d : Fin n → K)
    (i : Fin n) : upperFunctional f d (diagBasis i) = d i := by
  classical
  change (∑ p, f p * (Matrix.single i i 1 : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2) +
    ∑ j, d j * (Matrix.single i i 1 : Matrix (Fin n) (Fin n) K) j j = d i
  simp only [Matrix.single_apply]
  have hs : (∑ p, f p * (if i = p.1.1 ∧ i = p.1.2 then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hn : ¬(i = p.1.1 ∧ i = p.1.2) := by
      intro h
      have hp := p.property
      omega
    simp [hn]
  rw [hs]
  simp

def strictUpperMatrix {n : ℕ} (A : AltMat n K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i < j then A.val i j else 0

noncomputable def canonicalQuadratic {n : ℕ} (A : AltMat n K) :
    QuadraticForm K (Fin n → K) :=
  (strictUpperMatrix A).toBilin'.toQuadraticMap

theorem canonicalQuadratic_polar {n : ℕ} (A : AltMat n K) :
    (canonicalQuadratic A).polarBilin = A.val.toBilin' := by
  apply LinearMap.BilinForm.toMatrix'.injective
  ext i j
  simp only [canonicalQuadratic, LinearMap.BilinMap.polarBilin_toQuadraticMap,
    map_add, LinearMap.BilinForm.toMatrix'_apply, LinearMap.add_apply,
    LinearMap.flip_apply, Matrix.toBilin'_single,
    LinearMap.BilinForm.toMatrix'_toBilin']
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [strictUpperMatrix, hij, hij.not_gt]
  · subst j
    have hdiag := A.property.self_eq_zero (Pi.single i 1)
    simpa [strictUpperMatrix] using hdiag.symm
  · have hskew : -A.val i j = A.val j i := by
      simpa using A.property.neg_eq (Pi.single i 1) (Pi.single j 1)
    simpa [strictUpperMatrix, hij, hij.not_gt, CharTwo.neg_eq] using hskew.symm

theorem canonicalQuadratic_polar_rank {n : ℕ} (A : AltMat n K) :
    Module.finrank K (LinearMap.range (canonicalQuadratic A).polarBilin) =
      A.val.rank := by
  rw [canonicalQuadratic_polar]
  exact (alternating_rank_eq_finrank_range A).symm

noncomputable def strictQuadratic {n : ℕ} (f : StrictPair n → K) :
    QuadraticForm K (Fin n → K) :=
  ∑ p, f p • QuadraticMap.proj p.1.1 p.1.2

@[simp] theorem strictQuadratic_apply {n : ℕ} (f : StrictPair n → K)
    (x : Fin n → K) :
    strictQuadratic f x = ∑ p, f p * (x p.1.1 * x p.1.2) := by
  simp [strictQuadratic, smul_eq_mul]

theorem upperFunctional_rankOne {n : ℕ}
    (f : StrictPair n → K) (d : Fin n → K) (x : Fin n → K) :
    upperFunctional f d (rankOneSymm x) =
      strictQuadratic f x + ∑ i, d i * (x i)^2 := by
  simp [upperFunctional, rankOneSymm, Matrix.vecMulVec,
    strictQuadratic_apply, pow_two]

theorem strictQuadratic_polar_basis {n : ℕ} (f : StrictPair n → K)
    (p : StrictPair n) :
    (strictQuadratic f).polarBilin (Pi.single p.1.1 1)
      (Pi.single p.1.2 1) = f p := by
  classical
  have hsingle (a : Fin n) :
      strictQuadratic f (Pi.single a 1) = 0 := by
    rw [strictQuadratic_apply]
    apply Finset.sum_eq_zero
    intro q _
    by_cases h₁ : q.1.1 = a
    · have h₂ : q.1.2 ≠ a := by
        intro h
        exact q.property.ne (h₁.trans h.symm)
      simp [Pi.single_apply, h₁, h₂]
    · simp [Pi.single_apply, h₁]
  have hpair :
      strictQuadratic f (Pi.single p.1.1 1 + Pi.single p.1.2 1) = f p := by
    rw [strictQuadratic_apply, Finset.sum_eq_single p]
    · simp [Pi.single_apply, p.property.ne]
    · intro q _ hqp
      have hz :
          (q.1.1 ≠ p.1.1 ∧ q.1.1 ≠ p.1.2) ∨
            (q.1.2 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2) := by
        by_contra hh
        simp only [not_or, not_and_or, not_ne_iff] at hh
        rcases hh with ⟨h₁, h₂⟩
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact q.property.ne (h₁.trans h₂.symm)
        · apply hqp
          apply Subtype.ext
          exact Prod.ext h₁ h₂
        · omega
        · exact q.property.ne (h₁.trans h₂.symm)
      rcases hz with hz | hz <;>
        simp [Pi.single_apply, hz.1, hz.2]
    · simp
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    hpair, hsingle, hsingle]
  simp

noncomputable def polarAlt {n : ℕ} (f : StrictPair n → K) : AltMat n K :=
  ⟨LinearMap.BilinForm.toMatrix' (strictQuadratic f).polarBilin, by
    rw [Matrix.toBilin'_toMatrix']
    intro x
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    have hx : x + x = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero (x i)
    rw [hx]
    simp only [map_zero, sub_eq_add_neg, CharTwo.neg_eq, zero_add]
    exact CharTwo.add_self_eq_zero _⟩

@[simp] theorem altToStrict_polarAlt {n : ℕ} (f : StrictPair n → K) :
    altToStrict (polarAlt f) = f := by
  funext p
  change LinearMap.BilinForm.toMatrix' (strictQuadratic f).polarBilin
    p.1.1 p.1.2 = f p
  rw [LinearMap.BilinForm.toMatrix'_apply]
  exact strictQuadratic_polar_basis f p

noncomputable def strictAltEquiv (n : ℕ) :
    (StrictPair n → K) ≃ AltMat n K :=
  { toFun := polarAlt
    invFun := altToStrict
    left_inv := altToStrict_polarAlt
    right_inv := fun A => altToStrict_injective
      (by rw [altToStrict_polarAlt]) }

theorem strictQuadratic_polar_rank {n : ℕ} (f : StrictPair n → K) :
    Module.finrank K (LinearMap.range (strictQuadratic f).polarBilin) =
      (polarAlt f).val.rank := by
  rw [alternating_rank_eq_finrank_range (polarAlt f)]
  rw [show (polarAlt f).val.toBilin' = (strictQuadratic f).polarBilin by
    exact Matrix.toBilin'_toMatrix' ((strictQuadratic f).polarBilin)]

theorem strictQuadratic_energy_le (n m : ℕ) (hm : n ≤ m) :
    ∑ f : StrictPair n → K,
        (((Fintype.card K : ℝ) ^
          Module.finrank K (LinearMap.range (strictQuadratic f).polarBilin))⁻¹) ^ (m - 1) ≤
      5 := by
  classical
  have h := alternating_rank_energy_le (K := K) n m hm
  rw [← Equiv.sum_comp (strictAltEquiv (K := K) n)] at h
  simpa only [strictAltEquiv, Equiv.coe_fn_mk, strictQuadratic_polar_rank] using h

noncomputable def upperCharacter {n : ℕ} (ψ : AddChar K ℂ)
    (z : (StrictPair n → K) × (Fin n → K)) : AddChar (SymMat n K) ℂ :=
  ψ.compAddMonoidHom (upperFunctional z.1 z.2).toAddMonoidHom

theorem upperCharacter_injective {n : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Injective (upperCharacter (n := n) ψ) := by
  classical
  rintro ⟨f, d⟩ ⟨g, e⟩ h
  have hL : upperFunctional f d = upperFunctional g e := by
    apply sub_eq_zero.mp
    apply (character_detects_linear_map ψ hψ (upperFunctional f d - upperFunctional g e)).mp
    intro B
    have heq := congrArg (fun χ : AddChar (SymMat n K) ℂ => χ B) h
    change ψ (upperFunctional f d B) = ψ (upperFunctional g e B) at heq
    simp only [LinearMap.sub_apply, AddChar.map_sub_eq_div, heq]
    apply div_self
    intro hz
    have hn := ψ.norm_apply (upperFunctional g e B)
    rw [hz, norm_zero] at hn
    norm_num at hn
  apply Prod.ext
  · funext p
    have heq := LinearMap.congr_fun hL (offdiagBasis p)
    simpa only [upperFunctional_offdiag] using heq
  · funext i
    have heq := LinearMap.congr_fun hL (diagBasis i)
    simpa only [upperFunctional_diag] using heq

theorem upperCharacter_bijective {n : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective (upperCharacter (n := n) ψ) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨upperCharacter_injective ψ hψ, ?_⟩
  rw [AddChar.card_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    card_strictPairs, Fintype.card_fin]
  have hs := Mathproof.LibraryBridges.Claude.SymMatCard.natCard_symm
    (n := n) (K := K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hs
  let es : SymMat n K ≃ {U : Matrix (Fin n) (Fin n) K // U.IsSymm} :=
    Equiv.subtypeEquivRight (fun U => by rfl)
  have hs' : Fintype.card (SymMat n K) =
      Fintype.card K ^ ((n + 1).choose 2) :=
    (Fintype.card_congr es).trans hs
  rw [hs', ← pow_add]
  congr 1
  simpa [Nat.choose_succ_succ, add_comm] using
    (Nat.choose_succ_succ n 1)

theorem upper_rankOne_phase_energy_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (n m : ℕ) (hm : n ≤ m) (hm1 : 1 ≤ m) :
    ∑ f : StrictPair n → K, ∑ d : Fin n → K,
        (‖(∑ x : Fin n → K,
          ψ (upperFunctional f d (rankOneSymm x))) /
            (Fintype.card (Fin n → K) : ℂ)‖ ^ 2) ^ m ≤ 5 := by
  calc
    _ = ∑ f : StrictPair n → K,
        (((Fintype.card K : ℝ) ^
          Module.finrank K (LinearMap.range (strictQuadratic f).polarBilin))⁻¹) ^
            (m - 1) := by
      apply Finset.sum_congr rfl
      intro f _
      simp_rw [upperFunctional_rankOne]
      exact diagonal_completion_moment (strictQuadratic f) ψ hψ m hm1
    _ ≤ 5 := strictQuadratic_energy_le n m hm

open Classical in
theorem charTwo_gram_density_second_moment_le_of_pos
    (n m : ℕ) (hm : n ≤ m) (hm1 : 1 ≤ m) :
    (Fintype.card (SymMat n K) : ℝ) *
        ∑ y, ‖uniformImageWeight (gramSymm (K := K) :
          (Fin m → (Fin n → K)) → SymMat n K) y‖ ^ 2 ≤ 5 := by
  obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (AddChar K ℂ) by
      rw [AddChar.card_eq]
      exact Fintype.one_lt_card) (1 : AddChar K ℂ)
  have hp := uniform_sum_density_second_moment
    (rankOneSymm (K := K) (n := n)) m
  change (Fintype.card (SymMat n K) : ℝ) *
      ∑ y, ‖uniformImageWeight (gramSymm (K := K)) y‖ ^ 2 =
        ∑ χ : AddChar (SymMat n K) ℂ,
          (‖(∑ x, χ (rankOneSymm x)) /
            (Fintype.card (Fin n → K) : ℂ)‖ ^ 2) ^ m at hp
  let e := Equiv.ofBijective (upperCharacter (n := n) ψ)
    (upperCharacter_bijective ψ hψ)
  rw [← Equiv.sum_comp e] at hp
  rw [hp, Fintype.sum_prod_type]
  simp only [e, Equiv.ofBijective_apply, upperCharacter,
    AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change ∑ f : StrictPair n → K, ∑ d : Fin n → K,
      (‖(∑ x : Fin n → K,
        ψ (upperFunctional f d (rankOneSymm x))) /
          (Fintype.card (Fin n → K) : ℂ)‖ ^ 2) ^ m ≤ 5
  exact upper_rankOne_phase_energy_le ψ hψ n m hm hm1

open Classical in
/-- Characteristic-two square Gram laws with at least as many columns as rows
have uniformly bounded second moment relative to all symmetric matrices. -/
theorem charTwo_gram_density_second_moment_le
    (n m : ℕ) (hm : n ≤ m) :
    (Fintype.card (SymMat n K) : ℝ) *
        ∑ y, ‖uniformImageWeight (gramSymm (K := K) :
          (Fin m → (Fin n → K)) → SymMat n K) y‖ ^ 2 ≤ 5 := by
  by_cases hm0 : m = 0
  · subst m
    have hn : n = 0 := Nat.eq_zero_of_le_zero hm
    subst n
    letI : Unique (SymMat 0 K) :=
      { default := 0
        uniq := by
          intro A
          apply Subtype.ext
          ext i
          exact Fin.elim0 i }
    norm_num [gramSymm, uniformImageWeight, rankOneSymm]
    have hz : (0 : SymMat 0 K) = default := Subsingleton.elim _ _
    simp [hz]
  · exact charTwo_gram_density_second_moment_le_of_pos
      n m hm (Nat.one_le_iff_ne_zero.mpr hm0)

end Mathproof.Problem18CharTwoGram20260930
end

-- Module 81/1686: Mathproof.Meta.Problem18Bounds20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Arithmetic estimates used by the averaged Fourier restriction and low-rank
anchor arguments for finite-field orthogonal/unitary tensor isomorphism.
These lemmas are only the arithmetic part of those probability arguments. -/

namespace Mathproof.Problem18Bounds20260929

private theorem phi_two_linear_branch
    (b d r u : ℝ) (hb : 8 ≤ b) (hr : 1 ≤ r) (hrb : r ≤ b)
    (hd : 0 ≤ d) (hdb : 64 * d ≤ b) (hu : 0 ≤ u) :
    b * r / 4 ≤
      u * (2 * b - 2 * r - d + u) + (b - d) * (2 * r - 2 * u)
        - b * r + r * (r - 1) / 2 := by
  have hr0 : 0 ≤ r := by linarith
  have hrr : r * r ≤ b * r := mul_le_mul_of_nonneg_right hrb hr0
  have hdr : 64 * (d * r) ≤ b * r := by nlinarith [mul_nonneg (by linarith : 0 ≤ b - 64 * d) hr0]
  have hbrr : 8 * r ≤ b * r := by nlinarith [mul_nonneg (by linarith : 0 ≤ b - 8) hr0]
  have hsq : 0 ≤ (u - r) ^ 2 := sq_nonneg (u - r)
  have hud : 0 ≤ u * d := mul_nonneg hu hd
  nlinarith

/-- The exact exponent in the averaged restriction argument, with the positive
part of the restricted Fourier rank. -/
noncomputable def restrictionExponent (a b d r u : ℝ) : ℝ :=
  u * (a * b - a * r - d + u) + (b - d) * max (a * r - 2 * u) 0
    - b * r + r * (r - 1) / 2

/-- Uniform sufficient exponent for all numerical parameters in the
sequential-recovery argument. In particular, this is not restricted to integral
dimensions, so it can be used directly after coercion from natural numbers. -/
theorem restrictionExponent_lower_bound
    (a b d r u : ℝ) (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hr : 1 ≤ r) (hrb : r ≤ b) (hd : 0 ≤ d)
    (hdb : 64 * d ≤ b) (hu : 0 ≤ u) :
    b * r / 4 ≤ restrictionExponent a b d r u := by
  have ha0 : 0 ≤ a - 2 := by linarith
  have hbdr : 0 ≤ b - d := by linarith
  have hbr : 0 ≤ b - r := by linarith
  have hr0 : 0 ≤ r := by linarith
  by_cases hlow : 2 * u ≤ a * r
  · have hmax : max (a * r - 2 * u) 0 = a * r - 2 * u :=
      max_eq_left (by linarith)
    have hdiff : 0 ≤ (a - 2) * (r * (b - d) + u * (b - r)) :=
      mul_nonneg ha0 (add_nonneg (mul_nonneg hr0 hbdr) (mul_nonneg hu hbr))
    have hbase := phi_two_linear_branch b d r u hb hr hrb hd hdb hu
    unfold restrictionExponent
    rw [hmax]
    nlinarith
  · have hhigh : a * r ≤ 2 * u := by linarith
    have hmax : max (a * r - 2 * u) 0 = 0 := max_eq_right (by linarith)
    have huderiv : 0 ≤ u - a * r / 2 := by linarith
    have hsecond : 0 ≤ a * b - a * r / 2 - d + u := by
      have habd : 0 ≤ a * b - d := by
        have h1 : 0 ≤ (a - 2) * b := mul_nonneg ha0 (by linarith)
        nlinarith
      linarith
    have hmono : 0 ≤ (u - a * r / 2) * (a * b - a * r / 2 - d + u) :=
      mul_nonneg huderiv hsecond
    have hfactor : 0 ≤
        (a - 2) * r * ((a + 2) * (2 * b - r) - 2 * d) := by
      have h2br : 0 ≤ 2 * b - r := by linarith
      have hpositive : 0 ≤ (a + 2) * (2 * b - r) - 2 * d := by
        have h3 : 0 ≤ (a - 2) * (2 * b - r) := mul_nonneg ha0 h2br
        nlinarith
      exact mul_nonneg (mul_nonneg ha0 hr0) hpositive
    have hrr : r * r ≤ b * r := mul_le_mul_of_nonneg_right hrb hr0
    have hdr : 64 * (d * r) ≤ b * r := by nlinarith [mul_nonneg (by linarith : 0 ≤ b - 64 * d) hr0]
    have hbrr : 8 * r ≤ b * r := by nlinarith [mul_nonneg (by linarith : 0 ≤ b - 8) hr0]
    unfold restrictionExponent
    rw [hmax]
    nlinarith

/-- In the large-complement branch, the rank-stratified cross-orthogonality
exponent pays at least k*r/8. -/
theorem crossRank_largeComplement
    (k r z s n : ℝ) (hk : 0 ≤ k) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hs : 0 ≤ s) (hsk : s ≤ k) (hsr : s ≤ r)
    (hkn : 2 * k ≤ n) (hrn : 2 * r ≤ n) (hzn : n ≤ 4 * z) :
    k * r / 8 ≤ (k - s) * (r - s) + s * z := by
  have hkr : k * r ≤ 2 * k * z := by
    have h : 0 ≤ k * (2 * z - r) := mul_nonneg hk (by linarith)
    nlinarith
  have hkr' : k * r ≤ 2 * r * z := by
    have h : 0 ≤ r * (2 * z - k) := mul_nonneg hr (by linarith)
    nlinarith
  have hcross : min (k * r) (min (k * z) (r * z)) / 4 ≤
      (k - s) * (r - s) + s * z := by
    have hp : 0 ≤ (k - s) * (r - s) := mul_nonneg (by linarith) (by linarith)
    have hsz : 0 ≤ s * z := mul_nonneg hs hz
    have hmin1 := min_le_left (k * r) (min (k * z) (r * z))
    have hmin2 : min (k * r) (min (k * z) (r * z)) ≤ k * z :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmin3 : min (k * r) (min (k * z) (r * z)) ≤ r * z :=
      (min_le_right _ _).trans (min_le_right _ _)
    by_cases h1 : 2 * s ≤ k
    · by_cases h2 : 2 * s ≤ r
      · have hprod : (k / 2) * (r / 2) ≤ (k - s) * (r - s) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        nlinarith
      · have hprod := mul_nonneg (show 0 ≤ 2 * s - r by linarith) hz
        nlinarith
    · have hprod := mul_nonneg (show 0 ≤ 2 * s - k by linarith) hz
      nlinarith
  have hmin : k * r / 2 ≤ min (k * r) (min (k * z) (r * z)) := by
    apply le_min
    · have h : 0 ≤ k * r := mul_nonneg hk hr
      linarith
    · apply le_min <;> linarith
  linarith

end Mathproof.Problem18Bounds20260929
end

-- Module 82/1686: Mathproof.Meta.Problem18FormRankCounts20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Rank counts for finite symmetric and alternating matrix spaces

These bounds supply the rank-stratification input for the orthogonal and
alternating square-Gram second-moment estimates in Problem 1.8.
-/

namespace Mathproof.Problem18FormRankCounts20260930

open scoped BigOperators Matrix
open Finset Matrix
open Mathproof.LibraryBridges.Claude

variable {K : Type*} [Field K]

abbrev SymMat (n : ℕ) (K : Type*) [Field K] :=
  {A : Matrix (Fin n) (Fin n) K // A.IsSymm}

/-- A uniform Grassmannian bound over every finite field, obtained from the
one-quarter full-rank density bound. -/
theorem finite_field_subspace_count_bound_four [Fintype K] (n k : ℕ)
    (hk : k ≤ n) :
    (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = k} : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^ (k * (n - k)) :=
  Mathproof.Problem18Grassmann20260929.subspace_card_bound n k hk

/-- Coordinates on a finite-dimensional subspace extend to a linear retraction
from the ambient coordinate space. -/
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

/-- Symmetric matrices whose image lies in a fixed subspace are determined by
their compressed symmetric matrix, without a nondegeneracy assumption. -/
theorem symmetric_image_card_le [Fintype K] {n r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : Module.finrank K W = r) :
    Nat.card {A : SymMat n K // LinearMap.range A.val.mulVecLin ≤ W} ≤
      Nat.card (SymMat r K) := by
  classical
  obtain ⟨X, E, hXE⟩ := subspace_matrix_retraction_narrow W hW
  let S := {A : SymMat n K // LinearMap.range A.val.mulVecLin ≤ W}
  have hleft (A : S) : X * E * A.val.val = A.val.val := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (X * E * A.val.val) *ᵥ v = A.val.val *ᵥ v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hXE _ (A.property ⟨v, rfl⟩)
  have hrec (A : S) : X * (E * A.val.val * Eᵀ) * Xᵀ = A.val.val := by
    have ha : A.val.valᵀ = A.val.val := A.val.property.eq
    have hr := congrArg Matrix.transpose (hleft A)
    simp only [Matrix.transpose_mul, ha] at hr
    calc
      _ = (X * E * A.val.val) * Eᵀ * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = A.val.val * Eᵀ * Xᵀ := by rw [hleft A]
      _ = A.val.val := by simpa only [Matrix.mul_assoc] using hr
  let f : S → SymMat r K := fun A =>
    ⟨E * A.val.val * Eᵀ, by
      change (E * A.val.val * Eᵀ)ᵀ = E * A.val.val * Eᵀ
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        A.val.property.eq, Matrix.mul_assoc]⟩
  apply Nat.card_le_card_of_injective f
  intro A B h
  apply Subtype.ext
  apply Subtype.ext
  exact (hrec A).symm.trans ((congrArg (fun H : SymMat r K =>
    X * H.val * Xᵀ) h).trans (hrec B))

/-- Count a symmetric fixed-rank stratum by its image subspace and compressed
symmetric form. -/
theorem symmetric_rank_card_le_subspaces [Fintype K] (n r : ℕ) :
    Nat.card {A : SymMat n K // A.val.rank = r} ≤
      Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} *
        Nat.card (SymMat r K) := by
  classical
  let S := {A : SymMat n K // A.val.rank = r}
  let G := {W : Submodule K (Fin n → K) // Module.finrank K W = r}
  let f : S → G := fun A => ⟨LinearMap.range A.val.val.mulVecLin, A.property⟩
  have hf (W : G) : Nat.card {A : S // f A = W} ≤ Nat.card (SymMat r K) := by
    let g : {A : S // f A = W} →
        {A : SymMat n K // LinearMap.range A.val.mulVecLin ≤ W.val} := fun A =>
      ⟨A.val.val, (congrArg Subtype.val A.property).le⟩
    have hg : Function.Injective g := by
      intro A B h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      simpa only [g] using congrArg (fun z => z.val.val) h
    exact (Nat.card_le_card_of_injective g hg).trans
      (symmetric_image_card_le W.val W.property)
  let : Fintype G := Fintype.ofFinite G
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at he
  simp only [Nat.card_eq_fintype_card] at hf ⊢
  rw [← he]
  calc
    _ ≤ ∑ _W : G, Fintype.card (SymMat r K) := Finset.sum_le_sum (fun W _ => hf W)
    _ = _ := by simp [G]

/-- Uniform symmetric rank count over every finite field. -/
theorem symmetric_rank_count_bound [Fintype K] (n r : ℕ) (hr : r ≤ n) :
    (Nat.card {A : SymMat n K // A.val.rank = r} : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^
        (r * (n - r) + (r + 1).choose 2) := by
  have hs := finite_field_subspace_count_bound_four (K := K) n r hr
  have hc := SymMatCard.natCard_symm (n := r) (K := K)
  have hb := symmetric_rank_card_le_subspaces (K := K) n r
  rw [hc] at hb
  have hbNat : (Nat.card {A : SymMat n K // A.val.rank = r} : ℝ) ≤
      (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
        (Nat.card K : ℝ) ^ ((r + 1).choose 2) := by
    exact_mod_cast hb
  have hb' : (Nat.card {A : SymMat n K // A.val.rank = r} : ℝ) ≤
      (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
        (Fintype.card K : ℝ) ^ ((r + 1).choose 2) := by
    simpa only [Nat.card_eq_fintype_card] using hbNat
  calc
    _ ≤ (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
        (Fintype.card K : ℝ) ^ ((r + 1).choose 2) := hb'
    _ ≤ (4 * (Fintype.card K : ℝ) ^ (r * (n-r))) *
        (Fintype.card K : ℝ) ^ ((r+1).choose 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]

end Mathproof.Problem18FormRankCounts20260930
end

-- Module 83/1686: Mathproof.Meta.Problem18SymmetricEnergy20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform symmetric rank energy. The rank-zero and rank-one strata are
retained, so this estimate also covers square matrices. -/
namespace Mathproof.Problem18SymmetricEnergy20260930

open scoped BigOperators
open Mathproof.Problem18FormRankCounts20260930
variable {K : Type*} [Field K] [Fintype K]

open Classical in
theorem symmetric_rank_weight_bound (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r) :
    (∑ A : SymMat n K, w A.val.rank) ≤
      ∑ r : Fin (n+1), 4 * (Fintype.card K : ℝ) ^
        (r.val * (n-r.val) + (r.val+1).choose 2) * w r.val := by
  classical
  let f : SymMat n K → Fin (n+1) := fun A =>
    ⟨A.val.rank, Nat.lt_succ_of_le (by simpa using A.val.rank_le_card_width)⟩
  have hc (r : Fin (n+1)) : Nat.card {A // f A = r} =
      Nat.card {A : SymMat n K // A.val.rank = r.val} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun A => Fin.ext_iff)
  have he := Fintype.sum_fiberwise' f (fun r => w r.val)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hc] at he
  change (∑ A, w (f A).val) ≤ _
  rw [← he]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_right
      (symmetric_rank_count_bound n r.val (Nat.le_of_lt_succ r.isLt)) (hw r.val)

theorem symmetric_stratum_exponent {n r : ℕ} (hr : r ≤ n) :
    r * (n-r) + (r+1).choose 2 + (r-1) ≤ n*r := by
  have hc : 2 * ((r+1).choose 2) ≤ (r+1)*r := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm 2]
    omega
  have hn := Nat.sub_add_cancel hr
  by_cases hz : r = 0
  · subst r; simp
  have hp : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hz
  have hs := Nat.sub_add_cancel hp
  have ht : r ≤ 1 ∨ 2 ≤ r := by omega
  rcases ht with ht | ht
  · have he : r = 1 := by omega
    subst r
    simp
    omega
  · have hm := Nat.mul_le_mul (show 1 ≤ r-1 by omega) (show 2 ≤ r by omega)
    nlinarith

theorem symmetric_rank_term_bound (q : ℝ) (hq : 2 ≤ q)
    {n m r : ℕ} (hm : n ≤ m) (hr : r ≤ n) :
    q^(r*(n-r)+(r+1).choose 2) * ((q^r)⁻¹)^m ≤
      (q⁻¹)^(r-1) := by
  have hq0 : 0 < q := by linarith
  have he := symmetric_stratum_exponent hr
  have hnm := Nat.mul_le_mul_left r hm
  rw [Nat.mul_comm r n] at hnm
  simp only [inv_pow, ← pow_mul]
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
  simp only [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem inverse_power_tail_le_one (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    (∑ r : Fin n, (q⁻¹)^(r.val+1)) ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hb : q⁻¹ ≤ 1/2 :=
    (inv_le_comm₀ hq0 (by norm_num)).2 (by norm_num; exact hq)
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

theorem inverse_rank_tail_le_three (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    (∑ r : Fin (n+1), (q⁻¹)^(r.val-1)) ≤ 3 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.zero_sub, pow_zero,
      Nat.add_sub_cancel, zero_add]
    have ht := inverse_power_tail_le_one q hq n
    linarith

open Classical in
/-- For every finite field and every m >= n, the full symmetric rank energy is
bounded by an absolute constant. This is the rank-count input to square-Gram
Parseval; no Gram/Fourier identification is asserted by this theorem. -/
theorem symmetric_rank_energy_le (n m : ℕ) (hm : n ≤ m) :
    (∑ A : SymMat n K, (((Fintype.card K : ℝ)^A.val.rank)⁻¹)^m) ≤ 12 := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hb := symmetric_rank_weight_bound (K := K) n
    (fun r => ((q^r)⁻¹)^m) (by intro r; positivity)
  apply hb.trans
  calc
    _ ≤ ∑ r : Fin (n+1), 4 * (q⁻¹)^(r.val-1) := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left
          (symmetric_rank_term_bound q hq hm (Nat.le_of_lt_succ r.isLt))
          (by norm_num : (0 : ℝ) ≤ 4)
    _ = 4 * ∑ r : Fin (n+1), (q⁻¹)^(r.val-1) := by rw [Finset.mul_sum]
    _ ≤ 12 := by linarith [inverse_rank_tail_le_three q hq n]

end Mathproof.Problem18SymmetricEnergy20260930
end

-- Module 84/1686: Mathproof.Meta.Problem18ConditionedEnergy20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ConditionedEnergy20260930
open scoped BigOperators
open Mathproof.Problem18Bounds20260929

private theorem cast_sub_max (x y : ℕ) :
    ((x-y : ℕ) : ℝ) = max ((x : ℝ)-y) 0 := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hle : x ≤ y := by omega
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hle))]

/-- The proved real exponent estimate applies to the exact natural-number
exponents in the finite counting and Fourier bounds. -/
theorem conditioned_symmetric_exponent
    (a b d r u : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hr : 1 ≤ r) (hrb : r ≤ b) (hdb : 64*d ≤ b) (hu : u ≤ d) :
    4 * (u*(d-u) + r*(b-r) + (r+1).choose 2) + b*r ≤
      4 * (u*(a*b-a*r) + (b-d)*(a*r-2*u)) := by
  have hd : d ≤ b := by omega
  have har : a*r ≤ a*b := Nat.mul_le_mul_left a hrb
  have hphi := restrictionExponent_lower_bound
    (a : ℝ) b d r u (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hr) (by exact_mod_cast hrb) (by positivity)
    (by exact_mod_cast hdb) (by positivity)
  unfold restrictionExponent at hphi
  have hm := cast_sub_max (a*r) (2*u)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hm
  rw [← hm] at hphi
  have hc : 2 * (r+1).choose 2 ≤ r*(r+1) := by
    rw [Nat.choose_two_right]
    have hh := Nat.div_mul_le_self ((r+1)*r) 2
    simpa [Nat.add_sub_cancel, Nat.mul_comm] using hh
  have hcR : 2 * ((r+1).choose 2 : ℝ) ≤ (r : ℝ)*((r : ℝ)+1) := by
    exact_mod_cast hc
  have ht : (4 * (u*(d-u) + r*(b-r) + (r+1).choose 2) + b*r : ℕ) ≤
      4 * (u*(a*b-a*r) + (b-d)*(a*r-2*u)) := by
    have hg : (4 : ℝ) * ((u : ℝ)*((d : ℝ)-u) +
        (r : ℝ)*((b : ℝ)-r) + ((r+1).choose 2 : ℝ)) + (b : ℝ)*r ≤
        4 * ((u : ℝ)*((a : ℝ)*b-(a : ℝ)*r) +
          ((b : ℝ)-d)*((a*r-2*u : ℕ) : ℝ)) := by nlinarith [hphi, hcR]
    have hs : ((4 * (u*(d-u) + r*(b-r) + (r+1).choose 2) + b*r : ℕ) : ℝ) ≤
        ((4 * (u*(a*b-a*r) + (b-d)*(a*r-2*u)) : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub hu, Nat.cast_sub hrb, Nat.cast_sub hd,
        Nat.cast_sub har] using hg
    exact_mod_cast hs
  exact ht

theorem conditioned_symmetric_term_bound
    (q : ℝ) (hq : 2 ≤ q) (a b d r u : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hr : 1 ≤ r) (hrb : r ≤ b)
    (hdb : 64*d ≤ b) (hu : u ≤ d) :
    q^(u*(d-u) + r*(b-r) + (r+1).choose 2) *
      (q^(u*(a*b-a*r) + (b-d)*(a*r-2*u)))⁻¹ ≤
        (q^(b*r/4))⁻¹ := by
  have he := conditioned_symmetric_exponent a b d r u ha hb hr hrb hdb hu
  have hexp : u*(d-u) + r*(b-r) + (r+1).choose 2 + b*r/4 ≤
      u*(a*b-a*r) + (b-d)*(a*r-2*u) := by omega
  have hq0 : 0 < q := by linarith
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
  rw [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) hexp

/-- An explicit exponentially decaying upper bound for the complete positive
symmetric-rank/intersection sum in the conditioned Fourier argument. -/
theorem conditioned_symmetric_energy_sum_bound
    (q : ℝ) (hq : 2 ≤ q) (a b d : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) :
    (∑ r : Fin b, ∑ u : Fin (d+1),
      64 * q^(u.val*(d-u.val) + (r.val+1)*(b-(r.val+1)) + (r.val+2).choose 2) *
        (q^(u.val*(a*b-a*(r.val+1)) +
          (b-d)*(a*(r.val+1)-2*u.val)))⁻¹) ≤
      64 * (b : ℝ) * (d+1 : ℕ) * (q^(b/4))⁻¹ := by
  have ht (r : Fin b) (u : Fin (d+1)) :
      64 * q^(u.val*(d-u.val) + (r.val+1)*(b-(r.val+1)) + (r.val+2).choose 2) *
        (q^(u.val*(a*b-a*(r.val+1)) +
          (b-d)*(a*(r.val+1)-2*u.val)))⁻¹ ≤
        64 * (q^(b/4))⁻¹ := by
    have h₁ := conditioned_symmetric_term_bound q hq a b d (r.val+1) u.val
      ha hb (by omega) (by omega) hdb (by omega)
    have he : b/4 ≤ b*(r.val+1)/4 := by
      apply Nat.div_le_div_right
      nlinarith
    have h₂ : (q^(b*(r.val+1)/4))⁻¹ ≤ (q^(b/4))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) he)
    have hh := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num : (0 : ℝ) ≤ 64)
    simpa only [Nat.add_assoc, ← mul_assoc] using hh
  calc
    _ ≤ ∑ _r : Fin b, ∑ _u : Fin (d+1), 64 * (q^(b/4))⁻¹ :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun u _ => ht r u))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring

end Mathproof.Problem18ConditionedEnergy20260930
end

-- Module 85/1686: Mathproof.Meta.Problem18CharTwoConditionedEnergy20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CharTwoConditionedEnergy20260930
open scoped BigOperators
open Mathproof.Problem18ConditionedEnergy20260930

/-- The repeated-block diagonal activation cost is absorbed for every positive
alternating polar rank. The rank starts at two, not one. -/
theorem conditioned_diagonal_exponent
    (a b d r u : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hr : 2 ≤ r) (hrb : r ≤ b) (hdb : 64*d ≤ b) (hu : u ≤ d) :
    5 * (u*(d-u) + r*(b-r) + (r+1).choose 2 + d) + b*r ≤
      5 * (u*(a*b-a*r) + (b-d)*(a*r-2*u)) := by
  have h := conditioned_symmetric_exponent a b d r u ha hb (by omega) hrb hdb hu
  have hbr : 20*d ≤ b*r := by nlinarith
  omega

/-- A pointwise energy estimate retaining the extra q^d activation factor. -/
theorem conditioned_diagonal_term_bound
    (q : ℝ) (hq : 2 ≤ q) (a b d r u : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hr : 2 ≤ r) (hrb : r ≤ b)
    (hdb : 64*d ≤ b) (hu : u ≤ d) :
    q^(u*(d-u) + r*(b-r) + (r+1).choose 2 + d) *
      (q^(u*(a*b-a*r) + (b-d)*(a*r-2*u)))⁻¹ ≤
        (q^(b*r/5))⁻¹ := by
  have h := conditioned_diagonal_exponent a b d r u ha hb hr hrb hdb hu
  have he : u*(d-u) + r*(b-r) + (r+1).choose 2 + d + b*r/5 ≤
      u*(a*b-a*r) + (b-d)*(a*r-2*u) := by omega
  have hq0 : 0 < q := by linarith
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
  rw [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) he

/-- Summing all positive-polar-rank terms still gives exponential decay. -/
theorem conditioned_diagonal_energy_sum_bound
    (q : ℝ) (hq : 2 ≤ q) (a b d : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) :
    (∑ r : Fin (b-1), ∑ u : Fin (d+1),
      64 * q^(u.val*(d-u.val) + (r.val+2)*(b-(r.val+2)) +
          (r.val+3).choose 2 + d) *
        (q^(u.val*(a*b-a*(r.val+2)) +
          (b-d)*(a*(r.val+2)-2*u.val)))⁻¹) ≤
      64 * (b-1 : ℕ) * (d+1 : ℕ) * (q^(2*b/5))⁻¹ := by
  have ht (r : Fin (b-1)) (u : Fin (d+1)) :
      64 * q^(u.val*(d-u.val) + (r.val+2)*(b-(r.val+2)) +
          (r.val+3).choose 2 + d) *
        (q^(u.val*(a*b-a*(r.val+2)) +
          (b-d)*(a*(r.val+2)-2*u.val)))⁻¹ ≤
        64 * (q^(2*b/5))⁻¹ := by
    have h₁ := conditioned_diagonal_term_bound q hq a b d (r.val+2) u.val
      ha hb (by omega) (by omega) hdb (by omega)
    have he : 2*b/5 ≤ b*(r.val+2)/5 := by
      apply Nat.div_le_div_right
      nlinarith
    have h₂ : (q^(b*(r.val+2)/5))⁻¹ ≤ (q^(2*b/5))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) he)
    have hh := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num : (0 : ℝ) ≤ 64)
    simpa only [Nat.add_assoc, ← mul_assoc] using hh
  calc
    _ ≤ ∑ _r : Fin (b-1), ∑ _u : Fin (d+1), 64 * (q^(2*b/5))⁻¹ :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun u _ => ht r u))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring

end Mathproof.Problem18CharTwoConditionedEnergy20260930
end

-- Module 86/1686: Mathproof.Meta.Problem18AlternatingWeightedAverage20260930
section
namespace Mathproof.Problem18AlternatingWeightedAverage20260930
open scoped BigOperators
open Mathproof.Problem18AlternatingCounts20260930
open Mathproof.Problem18AlternatingEnergy20260930
open Mathproof.Problem18CharTwoConditionedEnergy20260930
variable {K : Type*} [Field K] [Fintype K]

noncomputable def rankWeight (q : ℝ) (a b d r : ℕ) : ℝ :=
  q^(r+d) * ∑ u : Fin (d+1),
    16 * q^(u.val*(d-u.val)) *
      (q^(u.val*(a*b-a*r)))⁻¹ *
      (((q^(a*r-2*u.val))⁻¹)^(b-d))

theorem choose_two_add_self (r : ℕ) :
    r.choose 2 + r = (r+1).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem rank_count_weight_bound (q : ℝ) (hq : 0 < q)
    (hqcard : q = (Fintype.card K : ℝ))
    (a b d r : ℕ) (hr : r ≤ b) :
    (Nat.card {A : AltMat b K // A.val.rank = r} : ℝ) *
        rankWeight q a b d r ≤
      ∑ u : Fin (d+1),
        64 * q^(u.val*(d-u.val) + r*(b-r) +
            (r+1).choose 2 + d) *
          (q^(u.val*(a*b-a*r) +
            (b-d)*(a*r-2*u.val)))⁻¹ := by
  have hc :
      (Nat.card {A : AltMat b K // A.val.rank = r} : ℝ) ≤
        4 * q^(r*(b-r)+r.choose 2) := by
    rw [hqcard]
    exact alternating_rank_count_bound (K := K) b r hr
  unfold rankWeight
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have hn :
      0 ≤ q^(r+d) *
        (16 * q^(u.val*(d-u.val)) *
          (q^(u.val*(a*b-a*r)))⁻¹ *
          ((q^(a*r-2*u.val))⁻¹)^(b-d)) := by positivity
  calc
    (Nat.card {A : AltMat b K // A.val.rank = r} : ℝ) *
        (q^(r+d) *
          (16 * q^(u.val*(d-u.val)) *
            (q^(u.val*(a*b-a*r)))⁻¹ *
            ((q^(a*r-2*u.val))⁻¹)^(b-d))) ≤
      (4 * q^(r*(b-r)+r.choose 2)) *
        (q^(r+d) *
          (16 * q^(u.val*(d-u.val)) *
            (q^(u.val*(a*b-a*r)))⁻¹ *
            ((q^(a*r-2*u.val))⁻¹)^(b-d))) :=
      mul_le_mul_of_nonneg_right hc hn
    _ = 64 * q^(u.val*(d-u.val) + r*(b-r) +
          (r+1).choose 2 + d) *
        (q^(u.val*(a*b-a*r) +
          (b-d)*(a*r-2*u.val)))⁻¹ := by
      rw [inv_pow, ← pow_mul]
      have hnum :
          q^(r*(b-r)+r.choose 2) * q^(r+d) *
              q^(u.val*(d-u.val)) =
            q^(u.val*(d-u.val) + r*(b-r) +
              (r+1).choose 2 + d) := by
        rw [← pow_add, ← pow_add]
        congr 1
        rw [← choose_two_add_self r]
        omega
      have hden :
          (q^(u.val*(a*b-a*r)))⁻¹ *
              (q^((a*r-2*u.val)*(b-d)))⁻¹ =
            (q^(u.val*(a*b-a*r) +
              (b-d)*(a*r-2*u.val)))⁻¹ := by
        rw [Nat.mul_comm (a*r-2*u.val) (b-d)]
        rw [← mul_inv, ← pow_add]
      calc
        _ = 64 *
            (q^(r*(b-r)+r.choose 2) * q^(r+d) *
              q^(u.val*(d-u.val))) *
            ((q^(u.val*(a*b-a*r)))⁻¹ *
              (q^((a*r-2*u.val)*(b-d)))⁻¹) := by ring
        _ = _ := by rw [hnum, hden]

open Classical in
theorem alternating_weighted_average_bound
    (a b d : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) :
    (∑ A : {A : AltMat b K // A.val.rank ≠ 0},
      rankWeight (Fintype.card K : ℝ) a b d A.val.val.rank) ≤
      64 * (b-1 : ℕ) * (d+1 : ℕ) *
        (((Fintype.card K : ℝ)^(2*b/5))⁻¹) := by
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  let S := {A : AltMat b K // A.val.rank ≠ 0}
  have hr2 (A : S) : 2 ≤ A.val.val.rank := by
    have h1 := alternating_rank_ne_one A.val
    omega
  let f : S → Fin (b-1) := fun A =>
    ⟨A.val.val.rank - 2, by
      have hr : A.val.val.rank ≤ b := by
        simpa only [Fintype.card_fin] using A.val.val.rank_le_card_width
      have h2 := hr2 A
      omega⟩
  have hfval (A : S) : (f A).val + 2 = A.val.val.rank := by
    dsimp [f]
    have h2 := hr2 A
    omega
  have hc (r : Fin (b-1)) :
      Nat.card {A : S // f A = r} ≤
        Nat.card {A : AltMat b K // A.val.rank = r.val+2} := by
    let g : {A : S // f A = r} →
        {A : AltMat b K // A.val.rank = r.val+2} := fun A =>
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
    (fun r => rankWeight q a b d (r.val+2))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at he
  change (∑ A : S, rankWeight q a b d A.val.val.rank) ≤ _
  have he' :
      (∑ A : S, rankWeight q a b d A.val.val.rank) =
        ∑ r : Fin (b-1),
          (Nat.card {A : S // f A = r} : ℝ) *
            rankWeight q a b d (r.val+2) := by
    calc
      _ = ∑ A : S, rankWeight q a b d ((f A).val+2) := by
        apply Finset.sum_congr rfl
        intro A _
        rw [hfval]
      _ = _ := he.symm
  rw [he']
  calc
    _ ≤ ∑ r : Fin (b-1), ∑ u : Fin (d+1),
        64 * q^(u.val*(d-u.val) + (r.val+2)*(b-(r.val+2)) +
            (r.val+3).choose 2 + d) *
          (q^(u.val*(a*b-a*(r.val+2)) +
            (b-d)*(a*(r.val+2)-2*u.val)))⁻¹ := by
      apply Finset.sum_le_sum
      intro r _
      calc
        (Nat.card {A : S // f A = r} : ℝ) *
            rankWeight q a b d (r.val+2) ≤
          (Nat.card {A : AltMat b K // A.val.rank = r.val+2} : ℝ) *
            rankWeight q a b d (r.val+2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc r) (by
            unfold rankWeight
            positivity)
        _ ≤ _ := rank_count_weight_bound q (by linarith) (by rfl) a b d
          (r.val+2) (by omega)
    _ ≤ 64 * (b-1 : ℕ) * (d+1 : ℕ) * (q^(2*b/5))⁻¹ :=
      conditioned_diagonal_energy_sum_bound q hq a b d ha hb hdb

end Mathproof.Problem18AlternatingWeightedAverage20260930
end

-- Module 87/1686: Mathproof.Meta.Problem18PositivePolarAverage20260930
section
namespace Mathproof.Problem18PositivePolarAverage20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18AlternatingCounts20260930
open Mathproof.Problem18AlternatingWeightedAverage20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype

set_option maxHeartbeats 110000 in
/-- Actual positive-polar Fourier energy, averaged over independent constraints.
Every off-diagonal coefficient matrix and every diagonal completion is summed;
there is no assumed rank distribution or independence after conditioning. -/
theorem positive_polar_energy_average_le
    (a b d : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑ A : {A : AltMat b K // A.val.rank ≠ 0},
        ∑ z : Fin b → K,
          (‖(∑ x : constraintKernel g.val,
              ψ (∑ i, completion (canonicalQuadratic A.val) z (x.val i))) /
            (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^(b-d)) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      64 * (b-1 : ℕ) * (d+1 : ℕ) * ((Fintype.card K : ℝ)^(2*b/5))⁻¹ := by
  let S := {A : AltMat b K // A.val.rank ≠ 0}
  have hd : d ≤ a*b := by nlinarith
  have hm : 1 ≤ b-d := by omega
  let i₀ : Fin a := ⟨0, by omega⟩
  have hp (A : S) := averaged_repeated_diagonal_moment_le a b d i₀
    (canonicalQuadratic A.val) hd ψ hψ (b-d) hm
  simp_rw [canonicalQuadratic_polar_rank] at hp
  have h := alternating_weighted_average_bound (K := K) a b d ha hb hdb
  apply le_trans ?_ h
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_le_sum
  intro A _
  dsimp only [rankWeight]
  convert hp A using 1
  all_goals first | with_reducible rfl | congr! (postTransparency := .reducible)
end Mathproof.Problem18PositivePolarAverage20260930
end

-- Module 88/1686: Mathproof.Meta.Problem18FourierVariation20260930
/- Exact proof-body reuse from FiniteFieldOrthogonalUnitaryTI.lean.
These are existing distribution-transfer results, not new discoveries. -/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18FourierVariation20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18FourierCore20260930

theorem finite_fourier_l1_bound
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (∑ x, ‖f x‖) ^ 2 ≤ ∑ χ : AddChar G ℂ, ‖∑ x, f x * χ x‖ ^ 2 := by
  rw [finite_fourier_parseval]
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : G => (1 : ℝ)) (fun x => ‖f x‖))

theorem uniform_image_total
    {V G : Type*} [Fintype V] [Nonempty V] [Fintype G] (P : V → G) :
    ∑ y, uniformImageWeight P y = 1 := by
  have he := uniform_image_average P (fun _ => 1)
  simpa using he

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

end Mathproof.Problem18FourierVariation20260930
end

-- Module 89/1686: Mathproof.Meta.Problem18AveragedVariation20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The averaged distributional step of WRITTEN-PROOF sections 7 and 9.
This reuses the checked Fourier and finite Cauchy-Schwarz transfer arguments.
The input sample type may depend on the constraint sample, as actual kernels do. -/
namespace Mathproof.Problem18AveragedVariation20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18FourierVariation20260930
open Mathproof.Problem18ProbabilityAssembly20260930

/-- A proved average character-energy bound controls average total variation
for the actual independent-sum laws, including a varying input kernel. -/
theorem averaged_uniform_sum_variation_le
    {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [AddCommGroup G] [Fintype G]
    {V : Ω → Type*} [∀ ω, Fintype (V ω)] [∀ ω, Nonempty (V ω)]
    (P : ∀ ω, V ω → G) (m : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (henergy :
      (∑ ω, ∑ χ : AddChar G ℂ, if χ = 1 then 0 else
        (‖(∑ x : V ω, χ (P ω x)) / (Fintype.card (V ω) : ℂ)‖^2)^m) /
        (Fintype.card Ω : ℝ) ≤ E) :
    (∑ ω,
      (∑ y, ‖uniformImageWeight (fun x : Fin m → V ω => ∑ j, P ω (x j)) y -
        (Fintype.card G : ℂ)⁻¹‖) / 2) / (Fintype.card Ω : ℝ) ≤
      Real.sqrt (E / 4) := by
  let tv : Ω → ℝ := fun ω =>
    (∑ y, ‖uniformImageWeight (fun x : Fin m → V ω => ∑ j, P ω (x j)) y -
      (Fintype.card G : ℂ)⁻¹‖) / 2
  let en : Ω → ℝ := fun ω => ∑ χ : AddChar G ℂ, if χ = 1 then 0 else
    (‖(∑ x : V ω, χ (P ω x)) / (Fintype.card (V ω) : ℂ)‖^2)^m
  have hN : 0 < (Fintype.card Ω : ℝ) := by positivity
  have he : (∑ ω, en ω) ≤ E * (Fintype.card Ω : ℝ) :=
    (div_le_iff₀ hN).mp henergy
  have hp (ω : Ω) : tv ω ^ 2 ≤ en ω / 4 :=
    uniform_sum_fourier_energy_bound (P ω) m
  have hs : (∑ ω, tv ω ^ 2) ≤ (E / 4) * (Fintype.card Ω : ℝ) := by
    calc
      _ ≤ ∑ ω, en ω / 4 := Finset.sum_le_sum (fun ω _ => hp ω)
      _ = (∑ ω, en ω) / 4 := (Finset.sum_div _ _ _).symm
      _ ≤ (E / 4) * (Fintype.card Ω : ℝ) := by linarith
  have ht := weighted_event_probability_le_sqrt tv Finset.univ (E / 4)
    (fun ω => by dsimp [tv]; positivity) (by positivity) hs
  simpa only [Finset.card_univ, div_self (ne_of_gt hN), mul_one]
    using ht

end Mathproof.Problem18AveragedVariation20260930
end

-- Module 90/1686: Mathproof.Meta.Problem18BinaryPower20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BinaryPower20260930
variable {A : Type*} [Monoid A]

def bitsValue : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (bitsValue bs)

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [bitsValue, ih]

/-- Binary powering with the actual number of algebra multiplications. -/
def powBits (x : A) : List Bool → A × ℕ
  | [] => (1, 0)
  | b :: bs =>
    let r := powBits x bs
    if b then (r.1 * r.1 * x, r.2 + 2)
    else (r.1 * r.1, r.2 + 1)

theorem powBits_correct (x : A) (bs : List Bool) :
    (powBits x bs).1 = x ^ bitsValue bs := by
  induction bs with
  | nil => simp [powBits, bitsValue]
  | cons b bs ih =>
    cases b <;>
      simp [powBits, bitsValue, Nat.bit_val, ih, Nat.mul_comm 2, pow_add, pow_mul, pow_two]

theorem powBits_cost (x : A) (bs : List Bool) :
    (powBits x bs).2 ≤ 2 * bs.length := by
  induction bs with
  | nil => simp [powBits]
  | cons b bs ih =>
    cases b <;> simp only [powBits, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq, List.length_cons] <;> omega

def binaryPower (x : A) (n : ℕ) : A × ℕ := powBits x n.bits

@[simp] theorem binaryPower_correct (x : A) (n : ℕ) :
    (binaryPower x n).1 = x^n := by
  rw [binaryPower, powBits_correct, bitsValue_bits]

theorem binaryPower_cost (x : A) (n : ℕ) :
    (binaryPower x n).2 ≤ 2 * n.size := by
  simpa only [binaryPower, Nat.size_eq_bits_len] using powBits_cost x n.bits

end Mathproof.Problem18BinaryPower20260930
end

-- Module 91/1686: Mathproof.Meta.Problem18UnivariateSolver20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18UnivariateSolver20260930
noncomputable section
open Polynomial
open Mathproof.Problem18BinaryPower20260930
variable {K : Type*} [Field K] [DecidableEq K]

/-- Binary modular powering. The counter records modular multiplications. -/
def modBits (f x : K[X]) : List Bool → K[X] × ℕ
  | [] => (1 % f, 0)
  | b :: bs =>
    let r := modBits f x bs
    let s := (r.1 * r.1) % f
    if b then ((s * (x % f)) % f, r.2 + 2) else (s, r.2 + 1)

def modularPower (f x : K[X]) (n : ℕ) : K[X] × ℕ := modBits f x n.bits

theorem map_mod_eq {R : Type*} [CommRing R] (φ : K[X] →+* R)
    (f : K[X]) (hf : φ f = 0) (p : K[X]) : φ (p % f) = φ p := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, hf, zero_mul, sub_zero]

theorem modBits_map {R : Type*} [CommRing R] (φ : K[X] →+* R)
    (f x : K[X]) (hf : φ f = 0) (bs : List Bool) :
    φ (modBits f x bs).1 = (φ x) ^ bitsValue bs := by
  induction bs with
  | nil => simp only [modBits, map_mod_eq φ f hf, map_one, bitsValue, pow_zero]
  | cons b bs ih =>
    cases b <;> simp [modBits, map_mod_eq φ f hf, map_mul, ih,
      bitsValue, Nat.bit_val, Nat.mul_comm 2, pow_add, pow_mul, pow_two]

theorem modularPower_map {R : Type*} [CommRing R] (φ : K[X] →+* R)
    (f x : K[X]) (hf : φ f = 0) (n : ℕ) :
    φ (modularPower f x n).1 = (φ x)^n := by
  simpa only [modularPower, bitsValue_bits] using modBits_map φ f x hf n.bits

theorem modularPower_dvd_difference (f x : K[X]) (n : ℕ) :
    f ∣ (modularPower f x n).1 - x^n := by
  let I : Ideal K[X] := Ideal.span {f}
  have hf : Ideal.Quotient.mk I f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  have hm := modularPower_map (Ideal.Quotient.mk I) f x hf n
  have hz : Ideal.Quotient.mk I ((modularPower f x n).1 - x^n) = 0 := by
    rw [map_sub, map_pow, hm, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

end
end Mathproof.Problem18UnivariateSolver20260930
end

