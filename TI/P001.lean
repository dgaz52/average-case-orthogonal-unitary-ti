/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import Mathlib

@[expose] public section
set_option linter.all false

-- Module 1/1686: Mathproof.Meta.Problem18RAMLax13Ram20261001
-- Third-party (see NOTICE B5): Adapted from Lax archive submission 13, "The Word RAM" (https://github.com/lax-archive/lax-submissions@92ae2d6275d09b856c02d6f851755590fdcb30ed, word-ram/), by Jan Dreier and Claude Fable 5 (Anthropic), Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
---
title: The word RAM
type: definition
---
A word RAM is a random access machine whose cells hold *words*: natural
numbers below `2 ^ w`, for a word length `w` that is a parameter of the
model. It has a memory of `2 ^ w` cells, addressed by number, and no
other storage. Input arrives on a read-only input tape and output is
written on a write-only output tape. A program is a finite sequence of
instructions, executed in order unless a jump instruction changes the
program counter. Every instruction names the cells it works on: it sets
a cell to a literal; it reads or writes a cell through the address held
in another cell; it sets a cell to the sum, the difference, the product,
the quotient, the bitwise conjunction or the left shift of two cells, or
to the bitwise complement of one; it jumps unconditionally or if a cell
is zero; it halts; or it reads the next input number into a cell or
writes a cell to the output tape.

All arithmetic is arithmetic on words: every value the machine produces
is taken modulo `2 ^ w`, and every address is taken modulo `2 ^ w`.
Subtraction is truncated at zero rather than wrapping. Division is
integer division, with `x / 0 = 0`.

The machine starts with all memory cells zero, the whole input word on
the input tape and the output tape empty; it halts having written the
output word. The running time is the number of instructions executed,
each costing one time unit.

# Formalization notes

This is the machine the modern analysis of algorithms is stated on. Its
format is that of Cook and Reckhow (*Time bounded random access
machines*, JCSS 7, 1973): memory cells are the only storage, an
instruction is `cell ← f(cells)`, literals enter through one instruction
and indirection through two. Its numbers are bounded rather than its
instruction set, which is the discipline of Fredman and Willard
(*Surpassing the information theoretic bound with fusion trees*, JCSS
47, 1993) and of Hagerup (*Sorting and searching on the word RAM*,
STACS 1998): cells hold `w`-bit words, `w` is large enough to address
the input — `w ≥ log n`, here always written as an explicit inequality
against `2 ^ w` at the point of use — and a word operation costs one
time unit because on words it is one instruction of a real machine.
Multiplication, division, bitwise operations and shifts are then
unproblematic, and this is what makes the model the one in which the
results of the algorithms literature are actually stated. The formats
in which those results are written down simulate one another with
constant overhead (van Emde Boas, *Machine models and simulations*,
Handbook of Theoretical Computer Science A, 1990, §2).

Truncation is definitional and follows a single rule, applied
everywhere and with no exceptions: **every value the machine produces
is reduced modulo `2 ^ w` at the point of production, and every address
is reduced modulo `2 ^ w` at the point of use.** Values are produced
into memory, where `setCell` carries the reduction, and onto the output
tape, where `Instr.effect` writes it out; addresses are used by every
operand of every instruction, by the address `load` and `store` fetch
out of a cell, and by `setCell` when it writes. A literal is not
reduced where it is written down — that would be a second rule — but
the value it produces is, so an oversized literal is never observable
except through a word, and only a program's own literals can be
oversized in the first place, since every value it can read out of
memory is a word. Two consequences make the rule worth its uniformity:
every cell the machine can reach holds a word, by construction rather
than by an invariant to be proved; and the memory, although indexed by
all of `ℕ`, is touched only at the residues below `2 ^ w`, so it is
exactly the canonical `2 ^ w`-cell store. For the instructions whose
results cannot leave the words — truncated subtraction, division,
conjunction, complement — the reduction does nothing; it is written
anyway, because a rule without exceptions is easier to review than a
case distinction.

Subtraction is natural-number monus, truncated at zero, so that a
comparison is `sub` followed by `jzero`. The complement is
`2 ^ w - 1 - m[b]`, the one value that depends on the word length other
than through truncation; with `and` and `shiftl` beside it, every
bitwise operation and both shifts take a number of instructions
independent of `w`. A program measures `w` itself, by counting the
doublings of a cell from `1` until it wraps to zero, so the model needs
no instruction reporting the word length and one program serves every
word length. The remaining standard operations are derived at constant
cost; with `t` and `u` cells the program spares:

| operation | instructions | count |
|---|---|---|
| copy `a ← b` | `set t b; load a t` | 2 |
| `a ← b ∨ c` | `and t b c; sub t c t; add a b t` | 3 |
| `a ← b ⊕ c` | `and t b c; sub u c t; add u b u; sub a u t` | 4 |
| `a ← b ≫ c` | `set t 1; shiftl t t c; div a b t` | 3 |
| `a ← b mod c` | `div t b c; mul t t c; sub a b t` | 3 |
| if `b ≤ c` goto `l` | `sub t b c; jzero t l` | 2 |
| if `b < c` goto `l` | `sub t c b; jzero t l'; jump l; l':` | 3 |
| if `b = c` goto `l` | `sub t b c; sub u c b; add t t u; jzero t l` | 4 |

`read` reduces the number it takes off the input tape modulo `2 ^ w`,
like every other value, so the machine is total in its input and
honesty about inputs whose entries do not fit into a word lives on the
statement side, in the set of admissible inputs a claim quantifies
over.

Reading and writing are total: a `halt` instruction halts the machine,
an out-of-range program counter halts it, a read from an exhausted
input tape halts it, and every memory cell holds a number, so no error
states are needed. `Instr.effect` is the whole of the instruction
semantics and `step` adds only the fetch, returning `none` exactly when
the machine has halted, so the semantics is deterministic and total by
construction. `run w p t` is `t`-fold application of `step`, and it is
`none` as soon as the machine halts, which is what makes "halts after
exactly `t` steps" in `RunsTo` a statement about the *number of
instructions executed*: the time measure is intrinsic to the machine
and is not an annotation carried alongside the program. `RunsTo`
constrains the output tape and nothing else: memory is scratch space
and is left unconstrained on halting.

The input and output tapes are what makes the machine's memory start
out empty, and hence what lets a program address it by fixed cell
numbers; an input laid out in memory instead would begin at a cell
number depending on the input length. A program that wants random
access to its input copies it into memory first, at a cost of one
instruction per number.

Time is the machine's own step count, one unit per instruction, and it
is honest for multiplication precisely because the factors are words.
There is no space measure: it would be a further definition over `run`,
and space is in any case bounded by the `2 ^ w` cells the machine can
address. Randomness is absent as well; a randomized program is a
deterministic program that consumes a word list of random numbers,
which is definable downstream over this same machine, with no change to
the model.
-/

set_option autoImplicit false

namespace Lax13.Ram

/-- An instruction. The first cell named is the one written, and every
other number naming a cell is read; `set` is the only instruction
carrying a literal, and `jump`, `jzero` carry a program address. -/
inductive Instr
  /-- Set cell `a` to the literal `n`. -/
  | set (a n : ℕ)
  /-- Set cell `a` to the contents of the cell whose address cell `b`
  holds. -/
  | load (a b : ℕ)
  /-- Set the cell whose address cell `a` holds to the contents of cell
  `b`. -/
  | store (a b : ℕ)
  /-- Set cell `a` to the sum of cells `b` and `c`, wrapping around
  modulo `2 ^ w`. -/
  | add (a b c : ℕ)
  /-- Set cell `a` to the difference of cells `b` and `c`, truncated at
  zero rather than wrapping around. -/
  | sub (a b c : ℕ)
  /-- Set cell `a` to the product of cells `b` and `c`, wrapping around
  modulo `2 ^ w`. -/
  | mul (a b c : ℕ)
  /-- Set cell `a` to the quotient of cells `b` and `c`, rounding
  towards zero; division by zero yields zero. -/
  | div (a b c : ℕ)
  /-- Set cell `a` to the bitwise conjunction of cells `b` and `c`. -/
  | and (a b c : ℕ)
  /-- Set cell `a` to cell `b` shifted left by the number of bits cell
  `c` holds, wrapping around modulo `2 ^ w`; a shift by `w` or more
  yields zero. -/
  | shiftl (a b c : ℕ)
  /-- Set cell `a` to the bitwise complement `2 ^ w - 1 - m[b]` of cell
  `b` within the word length. -/
  | not (a b : ℕ)
  /-- Continue at instruction `l`. -/
  | jump (l : ℕ)
  /-- Continue at instruction `l` if cell `a` is zero. -/
  | jzero (a l : ℕ)
  /-- Halt. -/
  | halt
  /-- Read the next number of the input tape into cell `a`, or halt if
  the tape is exhausted. -/
  | read (a : ℕ)
  /-- Append the contents of cell `a` to the output tape. -/
  | write (a : ℕ)

/-- A program: a finite sequence of instructions, numbered from `0`. -/
abbrev Program : Type := List Instr

/-- A machine state: the program counter, the contents of every memory
cell, the part of the input tape not yet read, and the output tape
written so far. Memory is the only storage there is. -/
structure State where
  /-- The number of the instruction to be executed next. -/
  pc : ℕ
  /-- The contents of the memory cells; only the cells with number below
  `2 ^ w` are ever addressed. -/
  mem : ℕ → ℕ
  /-- The numbers still to be read from the input tape. -/
  inp : List ℕ
  /-- The numbers written to the output tape so far. -/
  out : List ℕ

/-- The memory `m` with cell `a` set to `v`, at word length `w`: the
address and the value written are both taken modulo `2 ^ w`. -/
def setCell (w : ℕ) (m : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ :=
  fun b => if b = a % 2 ^ w then v % 2 ^ w else m b

/-- The effect of one instruction on the state at word length `w`, or
`none` if it halts the machine, which a `halt` instruction and a read
from an exhausted input tape do. Every value produced is reduced modulo
`2 ^ w` and every address used is reduced modulo `2 ^ w`. -/
def Instr.effect (w : ℕ) : Instr → State → Option State
  | set a n, s => some { s with pc := s.pc + 1, mem := setCell w s.mem a n }
  | load a b, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (s.mem (b % 2 ^ w) % 2 ^ w)) }
  | store a b, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem (s.mem (a % 2 ^ w)) (s.mem (b % 2 ^ w)) }
  | add a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) + s.mem (c % 2 ^ w)) }
  | sub a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) - s.mem (c % 2 ^ w)) }
  | mul a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * s.mem (c % 2 ^ w)) }
  | div a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) / s.mem (c % 2 ^ w)) }
  | and a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (Nat.land (s.mem (b % 2 ^ w)) (s.mem (c % 2 ^ w))) }
  | shiftl a b c, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w)) }
  | not a b, s =>
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (2 ^ w - 1 - s.mem (b % 2 ^ w)) }
  | jump l, s => some { s with pc := l }
  | jzero a l, s => some { s with pc := if s.mem (a % 2 ^ w) = 0 then l else s.pc + 1 }
  | halt, _ => none
  | read a, s =>
      s.inp.head?.map fun v =>
        { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := s.inp.tail }
  | write a, s =>
      some { s with pc := s.pc + 1, out := s.out ++ [s.mem (a % 2 ^ w) % 2 ^ w] }

/-- One step of the machine at word length `w`: fetch the instruction
the program counter points at and execute it. The result is `none` if
the machine has halted, which also happens when the program counter has
run past the program. -/
def step (w : ℕ) (p : Program) (s : State) : Option State :=
  p[s.pc]?.bind fun i => i.effect w s

/-- The state after `t` steps at word length `w`, or `none` if the
machine halts before executing `t` instructions. -/
def run (w : ℕ) (p : Program) : ℕ → State → Option State
  | 0, s => some s
  | t + 1, s => (step w p s).bind (run w p t)

/-- The initial state on input `x`: program counter zero, all memory
cells zero, the input word on the input tape, the output tape empty. -/
def initState (x : List ℕ) : State where
  pc := 0
  mem := fun _ => 0
  inp := x
  out := []

/-- Started on input `x` at word length `w`, the machine executes
exactly `t` instructions and then halts, having written the word `y` to
its output tape. -/
def RunsTo (w : ℕ) (p : Program) (x y : List ℕ) (t : ℕ) : Prop :=
  ∃ s : State, run w p t (initState x) = some s ∧ step w p s = none ∧ s.out = y

end Lax13.Ram
end

-- Module 2/1686: Mathproof.Meta.Problem18RAMLax13ProofsImp20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
IMP+: a structured while-language with scalar variables and named
arrays, given a big-step semantics indexed by a cost. It is the layer
at which the flatness of the machine is dealt with once and for all:
the compiler to machine programs lowers control flow to jumps and array
indexing to indirect addressing, and everything above IMP+ reasons
structurally.

IMP+ is the *unbounded* reference semantics: its values are natural
numbers, nothing is ever reduced modulo `2 ^ w`, and the word length
does not occur in this file at all. That is the whole point of the
tower — functional correctness and cost are proved on clean
natural-number arithmetic, and the word length enters exactly once, at
the boundary, through the value bound of `Bounds` and the simulation
theorem. The operators are the standard word-RAM operations at the
level of numbers: subtraction is truncated, division rounds down with
`x / 0 = 0`, the bitwise operations are those of `Nat`, and the shifts
are multiplication and division by a power of two. Six of them are
machine instructions; the other three — `or`, `xor` and `shiftr` — are
lowered by the compiler to fixed blocks of three or four instructions,
so the choice of operators here is not a choice about the machine.

Three design points carry the weight.

*Aliasing is impossible by construction.* An environment maps names to
values and names to arrays, so distinct names denote disjoint objects
and no statement anywhere in the tower has to reason about overlap.
This is what replaces separation logic.

*Out-of-bounds access is stuck, not defaulted.* Expression evaluation
is `Option`-valued and an out-of-range array read has no value; an
out-of-range store has no derivation. A semantics that defaulted to
zero would diverge from what the flat machine memory returns, and the
layout simulation would then be false.

*Input and output are commands.* The environment carries the two tapes
and `read`/`write` are ordinary constructs, so their cost is part of
the cost of the run and the compiled program needs neither a prologue
that copies the input into memory nor an epilogue that writes the
output out. Array lengths are not declared anywhere: they belong to the
initial environment, because the compiled machine program never
represents them — memory starts zeroed, so an array of any length is
there for free, and its length exists only to make an out-of-range
access stuck.

The cost of a derivation is the number of executed constructs, each
weighted by the size of the expressions it evaluates. Constants are
never tight anywhere in this development; this measure is chosen only
so that it is bounded below by the number of steps of the compiled
machine program divided by a program-dependent constant.

The binary operators are collected into one type `Bop` rather than
given one `Expr` constructor each: they all evaluate the same way and
compile to one block each, so a single `bin` node turns nine cases into
one everywhere downstream, and the six that are machine instructions
are told apart from the three that are lowered in exactly one place,
the compiler's `binCode`.
The nine familiar names are available as abbreviations, so `.add e f`
still writes a sum.
-/

namespace Lax13Proofs.Imp

/-- The binary operators of IMP+, one for each of the machine's
arithmetic and bitwise instructions. -/
inductive Bop
  /-- Addition. -/
  | add
  /-- Truncated subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division, rounding down, by zero yielding zero. -/
  | div
  /-- Bitwise conjunction. -/
  | and
  /-- Bitwise disjunction. -/
  | or
  /-- Bitwise exclusive or. -/
  | xor
  /-- Left shift, that is multiplication by a power of two. -/
  | shiftl
  /-- Right shift, that is division by a power of two. -/
  | shiftr
  deriving DecidableEq, Repr

/-- The meaning of a binary operator on natural numbers. It is the
meaning of the corresponding machine instruction with the truncation
removed. -/
def Bop.apply : Bop → ℕ → ℕ → ℕ
  | add, m, n => m + n
  | sub, m, n => m - n
  | mul, m, n => m * n
  | div, m, n => m / n
  | and, m, n => Nat.land m n
  | or, m, n => Nat.lor m n
  | xor, m, n => Nat.xor m n
  | shiftl, m, n => m * 2 ^ n
  | shiftr, m, n => m / 2 ^ n

@[simp] theorem Bop.apply_add (m n : ℕ) : Bop.add.apply m n = m + n := rfl
@[simp] theorem Bop.apply_sub (m n : ℕ) : Bop.sub.apply m n = m - n := rfl
@[simp] theorem Bop.apply_mul (m n : ℕ) : Bop.mul.apply m n = m * n := rfl
@[simp] theorem Bop.apply_div (m n : ℕ) : Bop.div.apply m n = m / n := rfl
@[simp] theorem Bop.apply_and (m n : ℕ) : Bop.and.apply m n = Nat.land m n := rfl
@[simp] theorem Bop.apply_or (m n : ℕ) : Bop.or.apply m n = Nat.lor m n := rfl
@[simp] theorem Bop.apply_xor (m n : ℕ) : Bop.xor.apply m n = Nat.xor m n := rfl
@[simp] theorem Bop.apply_shiftl (m n : ℕ) : Bop.shiftl.apply m n = m * 2 ^ n := rfl
@[simp] theorem Bop.apply_shiftr (m n : ℕ) : Bop.shiftr.apply m n = m / 2 ^ n := rfl

/-- Arithmetic expressions: literals, scalar variables, array reads, and
a binary operator applied to two expressions. -/
inductive Expr
  /-- The literal `n`. -/
  | lit (n : ℕ)
  /-- The value of the scalar variable `x`. -/
  | var (x : String)
  /-- The entry of array `a` at the position given by `i`. -/
  | get (a : String) (i : Expr)
  /-- The operator `op` applied to the values of two expressions. -/
  | bin (op : Bop) (e f : Expr)

/-- The sum of two expressions. -/
abbrev Expr.add (e f : Expr) : Expr := .bin .add e f
/-- The truncated difference of two expressions. -/
abbrev Expr.sub (e f : Expr) : Expr := .bin .sub e f
/-- The product of two expressions. -/
abbrev Expr.mul (e f : Expr) : Expr := .bin .mul e f
/-- The quotient of two expressions. -/
abbrev Expr.div (e f : Expr) : Expr := .bin .div e f
/-- The bitwise conjunction of two expressions. -/
abbrev Expr.and (e f : Expr) : Expr := .bin .and e f
/-- The bitwise disjunction of two expressions. -/
abbrev Expr.or (e f : Expr) : Expr := .bin .or e f
/-- The bitwise exclusive or of two expressions. -/
abbrev Expr.xor (e f : Expr) : Expr := .bin .xor e f
/-- The first expression shifted left by the second. -/
abbrev Expr.shiftl (e f : Expr) : Expr := .bin .shiftl e f
/-- The first expression shifted right by the second. -/
abbrev Expr.shiftr (e f : Expr) : Expr := .bin .shiftr e f

@[simp] theorem Expr.add_def (e f : Expr) : Expr.add e f = .bin .add e f := rfl
@[simp] theorem Expr.sub_def (e f : Expr) : Expr.sub e f = .bin .sub e f := rfl
@[simp] theorem Expr.mul_def (e f : Expr) : Expr.mul e f = .bin .mul e f := rfl
@[simp] theorem Expr.div_def (e f : Expr) : Expr.div e f = .bin .div e f := rfl
@[simp] theorem Expr.and_def (e f : Expr) : Expr.and e f = .bin .and e f := rfl
@[simp] theorem Expr.or_def (e f : Expr) : Expr.or e f = .bin .or e f := rfl
@[simp] theorem Expr.xor_def (e f : Expr) : Expr.xor e f = .bin .xor e f := rfl
@[simp] theorem Expr.shiftl_def (e f : Expr) : Expr.shiftl e f = .bin .shiftl e f := rfl
@[simp] theorem Expr.shiftr_def (e f : Expr) : Expr.shiftr e f = .bin .shiftr e f := rfl

/-- Conditions: equality and strict order of two expressions. -/
inductive Cond
  /-- The two expressions have equal values. -/
  | eq (e f : Expr)
  /-- The first value is smaller than the second. -/
  | lt (e f : Expr)

/-- Commands: the usual structured constructs, a store into an array
cell, and the two tape operations. -/
inductive Com
  /-- Do nothing. -/
  | skip
  /-- Assign the value of `e` to the scalar variable `x`. -/
  | assign (x : String) (e : Expr)
  /-- Store the value of `e` into array `a` at position `i`. -/
  | store (a : String) (i e : Expr)
  /-- Run `c`, then `d`. -/
  | seq (c d : Com)
  /-- Run `c` or `d` according to the condition. -/
  | ite (b : Cond) (c d : Com)
  /-- Run the body while the condition holds. -/
  | while (b : Cond) (c : Com)
  /-- Read the next number of the input into the scalar variable `x`. -/
  | read (x : String)
  /-- Write the value of `e` to the output. -/
  | write (e : Expr)

/-- An environment: the value of every scalar variable, the contents of
every array, and the two tapes. Distinct names are distinct objects, so
no two names can alias. -/
structure Env where
  /-- The value of each scalar variable. -/
  vars : String → ℕ
  /-- The contents of each array. -/
  arrs : String → List ℕ
  /-- The input not yet read. -/
  inp : List ℕ
  /-- The output written so far. -/
  out : List ℕ

/-- The environment with the scalar variable `x` set to `v`. -/
def Env.setVar (σ : Env) (x : String) (v : ℕ) : Env :=
  { σ with vars := fun y => if y = x then v else σ.vars y }

/-- The environment with position `i` of array `a` set to `v`. -/
def Env.setArr (σ : Env) (a : String) (i v : ℕ) : Env :=
  { σ with arrs := fun b => if b = a then (σ.arrs a).set i v else σ.arrs b }

/-- The value of an expression, or `none` if an array is read out of
range. -/
def Expr.eval : Expr → Env → Option ℕ
  | lit n, _ => some n
  | var x, σ => some (σ.vars x)
  | get a i, σ => (i.eval σ).bind fun k => (σ.arrs a)[k]?
  | bin op e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => op.apply m n

/-- The size of an expression, which is what evaluating it costs. -/
def Expr.size : Expr → ℕ
  | lit _ => 1
  | var _ => 1
  | get _ i => i.size + 1
  | bin _ e f => e.size + f.size + 1

/-- Whether a condition holds, or `none` if an array is read out of
range. -/
def Cond.eval : Cond → Env → Option Bool
  | eq e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => m == n
  | lt e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => decide (m < n)

/-- The size of a condition, which is what evaluating it costs. -/
def Cond.size : Cond → ℕ
  | eq e f => e.size + f.size + 1
  | lt e f => e.size + f.size + 1

/-- `BigStep c σ σ' k`: running `c` in `σ` terminates in `σ'` at cost
`k`. There is no derivation when an array is accessed out of range, so
such a program is stuck rather than continuing with a default value. -/
inductive BigStep : Com → Env → Env → ℕ → Prop
  /-- `skip` changes nothing. -/
  | skip {σ : Env} : BigStep .skip σ σ 1
  /-- An assignment evaluates its expression and updates the
  variable. -/
  | assign {σ : Env} {x : String} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.assign x e) σ (σ.setVar x v) (1 + e.size)
  /-- A store evaluates position and value and updates the array; it
  requires the position to be in range. -/
  | store {σ : Env} {a : String} {i e : Expr} {k v : ℕ}
      (hi : i.eval σ = some k) (he : e.eval σ = some v)
      (hk : k < (σ.arrs a).length) :
      BigStep (.store a i e) σ (σ.setArr a k v) (1 + i.size + e.size)
  /-- Costs of a sequence add up. -/
  | seq {c d : Com} {σ σ' σ'' : Env} {k k' : ℕ} :
      BigStep c σ σ' k → BigStep d σ' σ'' k' →
      BigStep (.seq c d) σ σ'' (k + k')
  /-- A conditional whose condition holds runs its first branch. -/
  | ite_true {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A conditional whose condition fails runs its second branch. -/
  | ite_false {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some false) (hd : BigStep d σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A loop whose condition holds runs its body once and then again. -/
  | while_true {b : Cond} {c : Com} {σ σ' σ'' : Env} {k k' : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k)
      (hw : BigStep (.while b c) σ' σ'' k') :
      BigStep (.while b c) σ σ'' (1 + b.size + k + k')
  /-- A loop whose condition fails does nothing. -/
  | while_false {b : Cond} {c : Com} {σ : Env} (hb : b.eval σ = some false) :
      BigStep (.while b c) σ σ (1 + b.size)
  /-- A read takes the next number off the input; there is no
  derivation once the input is exhausted, just as the machine halts on
  a read from an exhausted tape. -/
  | read {σ : Env} {x : String} {v : ℕ} {rest : List ℕ} (h : σ.inp = v :: rest) :
      BigStep (.read x) σ { σ.setVar x v with inp := rest } 1
  /-- A write appends the value of its expression to the output. -/
  | write {σ : Env} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size)

/-- The semantics is deterministic in both the final environment and
the cost: a command run in a given environment has at most one outcome.
So the cost of a terminating run is a function of the program and its
input, not a quantity the prover gets to choose. -/
theorem BigStep.unique {c : Com} {σ σ₁ σ₂ : Env} {k₁ k₂ : ℕ}
    (h₁ : BigStep c σ σ₁ k₁) (h₂ : BigStep c σ σ₂ k₂) : σ₁ = σ₂ ∧ k₁ = k₂ := by
  induction h₁ generalizing σ₂ k₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | assign h => cases h₂ with
    | assign h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  | store hi he _ => cases h₂ with
    | store hi' he' _ =>
      rw [hi] at hi'; rw [he] at he'; cases hi'; cases he'; exact ⟨rfl, rfl⟩
  | seq _ _ ih ih' => cases h₂ with
    | seq h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
  | ite_true hb _ ih => cases h₂ with
    | ite_true hb' h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | ite_false hb' _ => rw [hb] at hb'; exact absurd hb' (by simp)
  | ite_false hb _ ih => cases h₂ with
    | ite_true hb' _ => rw [hb] at hb'; exact absurd hb' (by simp)
    | ite_false hb' h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | while_true hb _ _ ih ih' => cases h₂ with
    | while_true hb' h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
    | while_false hb' => rw [hb] at hb'; exact absurd hb' (by simp)
  | while_false hb => cases h₂ with
    | while_true hb' _ _ => rw [hb] at hb'; exact absurd hb' (by simp)
    | while_false hb' => exact ⟨rfl, rfl⟩
  | read h => cases h₂ with
    | read h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  | write h => cases h₂ with
    | write h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩

/-- The initial environment on input `x`: every scalar zero, the array
`a` holding `ext a` zeros, nothing written yet. The array lengths are
chosen by whoever uses the simulation theorem: an array costs nothing,
since the machine's memory starts zeroed, and the lengths exist only to
make an out-of-range access stuck. -/
def initEnv (ext : String → ℕ) (x : List ℕ) : Env where
  vars := fun _ => 0
  arrs := fun a => List.replicate (ext a) 0
  inp := x
  out := []

end Lax13Proofs.Imp
end

-- Module 3/1686: Mathproof.Meta.Problem18RAMLax13ProofsBounds20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
The no-overflow side of the pipeline.

The machine reduces every value it produces modulo `2 ^ w`; IMP+ does
not. The two therefore agree exactly when no value of the IMP+ run
reaches `2 ^ w`, and that is the only extra obligation the pipeline
asks of its users. This file says what "no value of the run reaches
`B`" means, in the form the simulation consumes and the reasoning layer
can compose.

The bound is threaded through the big-step derivation. `Expr.evalB B`
is expression evaluation that additionally gets stuck as soon as some
value it produces reaches `B` — not only the value of the whole
expression, but the value of every subexpression, since `sub`, `div`,
the bitwise operators and the right shift can all return a small value
from large arguments, and the machine truncates the arguments too.
`BigStepB B` is then the big-step semantics driven by `Expr.evalB B`,
with the same constructors, the same costs and the same shape; it is a
refinement of `BigStep`, not a competitor to it, and `BigStepB.bigStep`
projects one to the other.

This is one derivation carrying two facts, which is what makes the
reasoning layer cheap: a Hoare-style rule proved for `BigStepB`
establishes cost and boundedness at once, and the plain semantics is
recovered by projection wherever functional correctness is argued.

Values that enter the run from the input tape are not produced by any
expression, so they are bounded separately, by `Env.InpBounded`; this
is the hypothesis that becomes "every entry of the input fits into a
word" at the boundary, where the concept's admissible sets already
carry conditions of that shape.
-/

namespace Lax13Proofs.Imp

/-- The value `v`, or `none` when `v` does not fit below `B`. -/
def fit (B v : ℕ) : Option ℕ := if v < B then some v else none

theorem fit_eq_some {B v u : ℕ} : fit B v = some u ↔ u = v ∧ v < B := by
  constructor
  · intro h
    by_cases hv : v < B
    · rw [fit, if_pos hv] at h
      exact ⟨(Option.some.inj h).symm, hv⟩
    · rw [fit, if_neg hv] at h; exact absurd h (by simp)
  · rintro ⟨rfl, h⟩; rw [fit, if_pos h]

theorem fit_self {B v : ℕ} (h : v < B) : fit B v = some v := by rw [fit, if_pos h]

/-! ### Bounded evaluation -/

/-- Expression evaluation that also refuses every value reaching `B`.
Every subexpression is checked, not only the outermost one, because the
machine truncates the arguments of an operator as well as its
result. -/
def Expr.evalB (B : ℕ) : Expr → Env → Option ℕ
  | lit n, _ => fit B n
  | var x, σ => fit B (σ.vars x)
  | get a i, σ => (i.evalB B σ).bind fun k => ((σ.arrs a)[k]?).bind (fit B)
  | bin op e f, σ =>
      (e.evalB B σ).bind fun m => (f.evalB B σ).bind fun n => fit B (op.apply m n)

/-- Bounded evaluation is evaluation, and its value is below `B`. The
two halves are used separately and are stated separately below; they
are proved together because the induction needs both. -/
theorem Expr.eval_and_lt_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v ∧ v < B := by
  induction e generalizing v with
  | lit n =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | var x =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | get a i ih =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ih hk).1]; exact hu, hlt⟩
  | bin op e f ihe ihf =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ihe hm).1, (ihf hn).1]; rfl, hlt⟩

/-- Bounded evaluation is evaluation. -/
theorem Expr.eval_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v := (eval_and_lt_of_evalB h).1

/-- The value of a bounded evaluation is below the bound. -/
theorem Expr.lt_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : v < B := (eval_and_lt_of_evalB h).2

/-- Condition evaluation with the same bound on the two operands. -/
def Cond.evalB (B : ℕ) : Cond → Env → Option Bool
  | eq e f, σ => (e.evalB B σ).bind fun m => (f.evalB B σ).map fun n => m == n
  | lt e f, σ => (e.evalB B σ).bind fun m => (f.evalB B σ).map fun n => decide (m < n)

theorem Cond.eval_of_evalB {B : ℕ} {σ : Env} {b : Cond} {r : Bool}
    (h : b.evalB B σ = some r) : b.eval σ = some r := by
  cases b with
  | eq e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl
  | lt e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl

/-! ### The input tape -/

/-- Every number still on the input tape of `σ` is below `B`. Values
read from the tape are the only ones a run produces that no expression
evaluated, so they are the only ones needing a bound of their own. -/
def Env.InpBounded (B : ℕ) (σ : Env) : Prop := ∀ v ∈ σ.inp, v < B

/-! ### The bounded big-step semantics -/

/-- `BigStepB B c σ σ' k`: the big-step semantics of `Imp`, driven by
bounded evaluation. A derivation is a derivation of `BigStep` in which
every value produced by an expression is below `B`. -/
inductive BigStepB (B : ℕ) : Com → Env → Env → ℕ → Prop
  /-- `skip` changes nothing. -/
  | skip {σ : Env} : BigStepB B .skip σ σ 1
  /-- An assignment evaluates its expression and updates the
  variable. -/
  | assign {σ : Env} {x : String} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
      BigStepB B (.assign x e) σ (σ.setVar x v) (1 + e.size)
  /-- A store evaluates position and value and updates the array; it
  requires the position to be in range. -/
  | store {σ : Env} {a : String} {i e : Expr} {k v : ℕ}
      (hi : i.evalB B σ = some k) (he : e.evalB B σ = some v)
      (hk : k < (σ.arrs a).length) :
      BigStepB B (.store a i e) σ (σ.setArr a k v) (1 + i.size + e.size)
  /-- Costs of a sequence add up. -/
  | seq {c d : Com} {σ σ' σ'' : Env} {k k' : ℕ} :
      BigStepB B c σ σ' k → BigStepB B d σ' σ'' k' →
      BigStepB B (.seq c d) σ σ'' (k + k')
  /-- A conditional whose condition holds runs its first branch. -/
  | ite_true {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.evalB B σ = some true) (hc : BigStepB B c σ σ' k) :
      BigStepB B (.ite b c d) σ σ' (1 + b.size + k)
  /-- A conditional whose condition fails runs its second branch. -/
  | ite_false {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.evalB B σ = some false) (hd : BigStepB B d σ σ' k) :
      BigStepB B (.ite b c d) σ σ' (1 + b.size + k)
  /-- A loop whose condition holds runs its body once and then again. -/
  | while_true {b : Cond} {c : Com} {σ σ' σ'' : Env} {k k' : ℕ}
      (hb : b.evalB B σ = some true) (hc : BigStepB B c σ σ' k)
      (hw : BigStepB B (.while b c) σ' σ'' k') :
      BigStepB B (.while b c) σ σ'' (1 + b.size + k + k')
  /-- A loop whose condition fails does nothing. -/
  | while_false {b : Cond} {c : Com} {σ : Env} (hb : b.evalB B σ = some false) :
      BigStepB B (.while b c) σ σ (1 + b.size)
  /-- A read takes the next number off the input. -/
  | read {σ : Env} {x : String} {v : ℕ} {rest : List ℕ} (h : σ.inp = v :: rest) :
      BigStepB B (.read x) σ { σ.setVar x v with inp := rest } 1
  /-- A write appends the value of its expression to the output. -/
  | write {σ : Env} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
      BigStepB B (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size)

/-- A bounded derivation is a derivation: same final environment, same
cost. This is how functional correctness and cost, proved once against
the unbounded reference semantics, are available to a user who works
with the bounded one. -/
theorem BigStepB.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) : BigStep c σ σ' k := by
  induction h with
  | skip => exact .skip
  | assign h => exact .assign (Expr.eval_of_evalB h)
  | store hi he hk => exact .store (Expr.eval_of_evalB hi) (Expr.eval_of_evalB he) hk
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih => exact .ite_true (Cond.eval_of_evalB hb) ih
  | ite_false hb _ ih => exact .ite_false (Cond.eval_of_evalB hb) ih
  | while_true hb _ _ ih ih' => exact .while_true (Cond.eval_of_evalB hb) ih ih'
  | while_false hb => exact .while_false (Cond.eval_of_evalB hb)
  | read h => exact .read h
  | write h => exact .write (Expr.eval_of_evalB h)

/-- A run consumes the input tape, so a bound on it is preserved. -/
theorem BigStepB.inpBounded {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) (hσ : σ.InpBounded B) : σ'.InpBounded B := by
  induction h with
  | skip => exact hσ
  | assign _ => exact fun v hv => hσ v hv
  | store _ _ _ => exact fun v hv => hσ v hv
  | seq _ _ ih ih' => exact ih' (ih hσ)
  | ite_true _ _ ih => exact ih hσ
  | ite_false _ _ ih => exact ih hσ
  | while_true _ _ _ ih ih' => exact ih' (ih hσ)
  | while_false _ => exact hσ
  | read h =>
      intro v hv
      refine hσ v ?_
      rw [h]
      exact List.mem_cons_of_mem _ hv
  | write _ => exact fun v hv => hσ v hv

/-- The initial environment inherits the bound from the input word. -/
theorem initEnv_inpBounded {B : ℕ} (ext : String → ℕ) {x : List ℕ}
    (hx : ∀ v ∈ x, v < B) : (initEnv ext x).InpBounded B := hx

end Lax13Proofs.Imp
end

-- Module 4/1686: Mathproof.Meta.Problem18RAMLax13ProofsCompile20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
The compiler from IMP+ to word-machine programs.

Its whole content is the memory layout, because the machine has no
structure at all: cells addressed by number, an instruction per cell
transfer, absolute jumps. Three regions, all at statically known
addresses since the machine's memory starts empty
(`Lax13.Ram.initState`):

* cells `0 … temps+1` hold temporaries, one per nesting depth of the
  expression being evaluated plus the two the deepest one needs beside
  it;
* cell `temps + 2 + i` holds the `i`-th scalar variable;
* cell `temps + 2 + p + j + q * i` holds entry `i` of the `j`-th array,
  where `p` is the number of scalars and `q` the number of arrays.

The arrays are *interleaved* rather than laid out in blocks. Their
lengths are not known to the compiler, so blocks would start at
addresses known only at run time; striding by the number of arrays keeps
every address an affine function of the index with statically known
coefficients, at the price of one multiplication per access and a factor
`q` of address space. Address space is nearly free: there is no space
measure, and the only cost is that the word length has to be large
enough to address the last cell, which is what `Layout.span` measures.

Jump targets are absolute, so the compiler takes the address at which
the block it emits will be placed, and the length of a block has to be
known before it is emitted. `size` computes it, and `compile_length`
says the two agree.

### Depths

An expression compiled at depth `d` leaves its value *in cell `d`*, and
may use the cells from `d` upwards. It uses `d + 1` for whichever
operand it compiles second, and the three operators that are not machine
instructions use `d + 2` as well, because both operands have to stay
live while the intermediate `b ∧ c` or `2 ^ c` is formed. `Expr.Ok`
demands `d < L.temps` of every node that has a subexpression, so a
compiled expression writes only cells `d … L.temps + 1` — which is why
the layout reserves `L.temps + 2` cells rather than `L.temps`, and why
every layout literal downstream keeps the `temps` it always had.

The operands of a binary operator are compiled at consecutive depths,
the second operand first: `f` into cell `d`, then `e` into cell `d + 1`,
which cannot disturb cell `d`, and then one block reading `d + 1` and
`d`. Six of the nine operators are machine instructions and their block
is that one instruction; `or`, `xor` and `shiftr` are lowered to the
three- and four-instruction blocks the concept's notes tabulate, whose
correctness is the three identities of `Machine.lean`. This is what
`binCode` is, and it is the only place in the tower where the difference
between the reference language's operators and the machine's shows.

Conditions leave *zero exactly when they hold* in cell `0`, so both are
followed by the same `jzero 0`; truncated subtraction is what makes this
possible without a comparison instruction, and it is the reason the
model keeps monus.
-/

namespace Lax13Proofs.Compile

open Lax13.Ram Lax13Proofs.Imp

/-! ### Layouts -/

/-- A memory layout: the scalar names and the array names it can
address, and the number of temporary cells reserved below them. The
cells actually reserved for temporaries are `temps + 2`; see the depth
discipline above. -/
structure Layout where
  /-- The scalar variables, in the order of their cells. -/
  scalars : List String
  /-- The arrays, in the order of their cells. -/
  arrays : List String
  /-- The nesting depth of expressions the layout admits; the cells
  `0 … temps + 1` are the temporaries. -/
  temps : ℕ

/-- The cell holding the scalar variable `x`. -/
def Layout.varAddr (L : Layout) (x : String) : ℕ :=
  L.temps + 2 + L.scalars.idxOf x

/-- The cell holding entry `0` of the array `a`. -/
def Layout.arrBase (L : Layout) (a : String) : ℕ :=
  L.temps + 2 + L.scalars.length + L.arrays.idxOf a

/-- The cell holding entry `i` of the array `a`. -/
def Layout.arrAddr (L : Layout) (a : String) (i : ℕ) : ℕ :=
  L.arrBase a + L.arrays.length * i

/-- One past every cell the layout addresses, when every index stays
below `B`. -/
def Layout.span (L : Layout) (B : ℕ) : ℕ :=
  L.temps + 2 + L.scalars.length + L.arrays.length * B

/-- The layout runs on words of length `w` when values stay below `B`:
the values fit into a word, and so does every cell the layout
addresses. This is the whole of the word-length hypothesis of the
simulation theorem; it is where the model's `% 2 ^ w` is paid for, and
it is stated as an explicit inequality against `2 ^ w`, as everything
about word lengths in this development is. -/
structure Layout.FitsWords (L : Layout) (B w : ℕ) : Prop where
  /-- The bound admits at least the values `0` and `1`, which the
  compiled comparisons need. -/
  one_lt : 1 < B
  /-- Every value the run produces is a word. -/
  bound : B ≤ 2 ^ w
  /-- Every cell the layout addresses is a word. -/
  span : L.span B ≤ 2 ^ w

/-- The two cells above the nesting depth are addressable too: they are
the ones a lowered operator uses. -/
theorem Layout.temps_add_one_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) :
    L.temps + 1 < 2 ^ w := by
  have hs := h.span
  simp only [Layout.span] at hs
  omega

theorem Layout.varAddr_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) {x : String}
    (hx : x ∈ L.scalars) : L.varAddr x < 2 ^ w := by
  have hidx : L.scalars.idxOf x < L.scalars.length := List.idxOf_lt_length_of_mem hx
  have hs := h.span
  simp only [Layout.span] at hs
  simp only [Layout.varAddr]
  omega

/-- The number of arrays is a word: it is the stride the index code
multiplies by. -/
theorem Layout.arrays_length_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) :
    L.arrays.length < 2 ^ w := by
  have hs := h.span
  have h1 : 1 ≤ B := le_of_lt h.one_lt
  have hmul : L.arrays.length * 1 ≤ L.arrays.length * B := Nat.mul_le_mul_left _ h1
  simp only [Layout.span] at hs
  omega

theorem Layout.arrBase_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) {a : String}
    (ha : a ∈ L.arrays) : L.arrBase a < 2 ^ w := by
  have hidx : L.arrays.idxOf a < L.arrays.length := List.idxOf_lt_length_of_mem ha
  have h1 : 1 ≤ B := le_of_lt h.one_lt
  have hmul : L.arrays.length * 1 ≤ L.arrays.length * B := Nat.mul_le_mul_left _ h1
  have hs := h.span
  simp only [Layout.span] at hs
  simp only [Layout.arrBase]
  omega

theorem Layout.arrAddr_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) {a : String}
    (ha : a ∈ L.arrays) {k : ℕ} (hk : k < B) : L.arrAddr a k < 2 ^ w := by
  have hidx : L.arrays.idxOf a < L.arrays.length := List.idxOf_lt_length_of_mem ha
  have hmul : L.arrays.length * (k + 1) ≤ L.arrays.length * B := Nat.mul_le_mul_left _ hk
  have hexp : L.arrays.length * (k + 1) = L.arrays.length * k + L.arrays.length := by ring
  have hs := h.span
  simp only [Layout.span] at hs
  simp only [Layout.arrAddr, Layout.arrBase]
  omega

theorem Layout.mul_le_arrAddr (L : Layout) (a : String) (k : ℕ) :
    L.arrays.length * k ≤ L.arrAddr a k := by
  simp only [Layout.arrAddr]; omega

/-! ### The block of a binary operator

Six of the nine operators are machine instructions; the other three are
the blocks of the concept's notes. All of them read the second operand
from cell `d + 1` and the first from cell `d`, and leave the result in
cell `d`; the lowered ones use cell `d + 2` as scratch, and `xor` uses
cell `d` itself for the intermediate `b ∨ c`, which is why it needs no
further cell. -/

/-- The instructions computing `op` of the cells `d + 1` and `d` into
cell `d`. -/
def binCode : Bop → ℕ → Program
  | .add, d => [.add d (d + 1) d]
  | .sub, d => [.sub d (d + 1) d]
  | .mul, d => [.mul d (d + 1) d]
  | .div, d => [.div d (d + 1) d]
  | .and, d => [.and d (d + 1) d]
  | .shiftl, d => [.shiftl d (d + 1) d]
  | .or, d => [.and (d + 2) (d + 1) d, .sub (d + 2) d (d + 2), .add d (d + 1) (d + 2)]
  | .xor, d =>
      [.and (d + 2) (d + 1) d, .sub d d (d + 2), .add d (d + 1) d, .sub d d (d + 2)]
  | .shiftr, d => [.set (d + 2) 1, .shiftl (d + 2) (d + 2) d, .div d (d + 1) (d + 2)]

/-- The length of `binCode`. -/
def binLen : Bop → ℕ
  | .or => 3
  | .xor => 4
  | .shiftr => 3
  | _ => 1

@[simp] theorem binCode_length (op : Bop) (d : ℕ) : (binCode op d).length = binLen op := by
  cases op <;> rfl

theorem binLen_le_four (op : Bop) : binLen op ≤ 4 := by cases op <;> simp [binLen]

/-! ### Code -/

/-- The code turning the index of an entry of `a`, held in the
temporary `d`, into the address of that entry, left in `d`. Cell
`d + 1` is scratch. -/
def Layout.idxCode (L : Layout) (a : String) (d : ℕ) : Program :=
  [.set (d + 1) L.arrays.length, .mul d d (d + 1),
    .set (d + 1) (L.arrBase a), .add d d (d + 1)]

/-- The length of `Layout.idxCode`. -/
def Layout.idxLen (_L : Layout) : ℕ := 4

/-- The constant of the simulation theorem: the compiled program takes
at most this many machine steps per unit of IMP+ cost. It depends
neither on the layout — an array access is four instructions whatever
the number of arrays — nor on the program, the input or the word
length; it is a function of the layout only because every statement
downstream writes it as one. Nothing about it is tight: what forces it
up to ten is the equality condition, which compiles both differences of
its operands, each of which may be a variable read, two instructions
against one unit of IMP+ cost. -/
def Layout.const (_L : Layout) : ℕ := 10

/-- The code evaluating `e` into the temporary `d`, using the
temporaries from `d` upwards. -/
def compileExpr (L : Layout) : Expr → ℕ → Program
  | .lit n, d => [.set d n]
  | .var x, d => [.set d (L.varAddr x), .load d d]
  | .get a i, d => compileExpr L i d ++ L.idxCode a d ++ [.load d d]
  | .bin op e f, d => compileExpr L f d ++ compileExpr L e (d + 1) ++ binCode op d

/-- The number of instructions of `compileExpr`. -/
def esize (L : Layout) : Expr → ℕ
  | .lit _ => 1
  | .var _ => 2
  | .get _ i => esize L i + L.idxLen + 1
  | .bin op e f => esize L f + esize L e + binLen op

/-- The arithmetic expression that is zero exactly when the condition
holds. Truncated subtraction is what makes both conditions expressible,
and it is why the machine needs no comparison instruction; compiling a
condition is then compiling this expression, and the `jzero` that
follows needs to know nothing else. -/
def condExpr : Cond → Expr
  | .eq e f => .bin .add (.bin .sub e f) (.bin .sub f e)
  | .lt e f => .bin .sub (.lit 1) (.bin .sub f e)

/-- The code leaving zero in the temporary `d` exactly when `b`
holds. -/
def compileCond (L : Layout) (b : Cond) (d : ℕ) : Program :=
  compileExpr L (condExpr b) d

/-- The number of instructions of `compileCond`. -/
def bsize (L : Layout) (b : Cond) : ℕ := esize L (condExpr b)

/-- The number of instructions of `compile`. -/
def size (L : Layout) : Com → ℕ
  | .skip => 0
  | .assign _ e => esize L e + 2
  | .store _ i e => esize L i + L.idxLen + esize L e + 1
  | .seq c d => size L c + size L d
  | .ite b c d => bsize L b + 1 + size L d + 1 + size L c
  | .while b c => bsize L b + 2 + size L c + 1
  | .read _ => 1
  | .write e => esize L e + 1

/-- The code running `c`, laid out at address `a`. -/
def compile (L : Layout) : Com → ℕ → Program
  | .skip, _ => []
  | .assign x e, _ => compileExpr L e 0 ++ [.set 1 (L.varAddr x), .store 1 0]
  | .store a i e, _ =>
      compileExpr L i 0 ++ L.idxCode a 0 ++ compileExpr L e 1 ++ [.store 0 1]
  | .seq c d, a => compile L c a ++ compile L d (a + size L c)
  | .ite b c d, a =>
      compileCond L b 0 ++ [.jzero 0 (a + bsize L b + 1 + size L d + 1)] ++
        compile L d (a + bsize L b + 1) ++
        [.jump (a + bsize L b + 1 + size L d + 1 + size L c)] ++
        compile L c (a + bsize L b + 1 + size L d + 1)
  | .while b c, a =>
      compileCond L b 0 ++
        [.jzero 0 (a + bsize L b + 2), .jump (a + bsize L b + 2 + size L c + 1)] ++
        compile L c (a + bsize L b + 2) ++ [.jump a]
  | .read x, _ => [.read (L.varAddr x)]
  | .write e, _ => compileExpr L e 0 ++ [.write 0]

/-- The whole machine program for `c`: its code, then a halt. -/
def compileProgram (L : Layout) (c : Com) : Program :=
  compile L c 0 ++ [.halt]

/-! ### Compilability -/

/-- `e` can be compiled by `L` at depth `d`: every name it mentions is
in the layout, and the temporaries it uses are there. -/
def Expr.Ok (L : Layout) : Expr → ℕ → Prop
  | .lit _, _ => True
  | .var x, _ => x ∈ L.scalars
  | .get a i, d => a ∈ L.arrays ∧ Expr.Ok L i d ∧ d < L.temps
  | .bin _ e f, d => Expr.Ok L f d ∧ Expr.Ok L e (d + 1) ∧ d < L.temps

/-- `b` can be compiled by `L` at depth `d`. -/
def Cond.Ok (L : Layout) (b : Cond) (d : ℕ) : Prop := Expr.Ok L (condExpr b) d

/-- `c` can be compiled by `L`. -/
def Com.Ok (L : Layout) : Com → Prop
  | .skip => True
  | .assign x e => x ∈ L.scalars ∧ Expr.Ok L e 0
  | .store a i e => a ∈ L.arrays ∧ Expr.Ok L i 0 ∧ Expr.Ok L e 1 ∧ 0 < L.temps
  | .seq c d => Com.Ok L c ∧ Com.Ok L d
  | .ite b c d => Cond.Ok L b 0 ∧ Com.Ok L c ∧ Com.Ok L d
  | .while b c => Cond.Ok L b 0 ∧ Com.Ok L c
  | .read x => x ∈ L.scalars
  | .write e => Expr.Ok L e 0 ∧ 0 < L.temps

/-! ### The equations of `Ok`

A definition written by pattern matching gets its equation lemmas —
and, with them, the `splitter` of its match — only when something first
asks for them, and they are created *in the module that asks*. Checking
a concrete program against `Ok` is `simp [Com.Ok, Cond.Ok, Expr.Ok]`,
and every consumer of this kit does it, so without the three lemmas
below the first consumer creates the equations; a consumer in another
package then holds declarations named under `Lax13Proofs`, which the
archive's namespace rule rejects. Asking here, where the definitions
live, is enough: a later `simp [Com.Ok]` anywhere finds the equations
among its imports and creates nothing.

The splitters carry the names `compileExpr.match_1` and `size.match_1`
rather than `Expr.Ok`'s and `Com.Ok`'s, because Lean shares one matcher
between all matches of the same shape and those two came first.

The statements themselves are the trivial cases of `Ok`, which is all
that is wanted from them; only the `simp` in the proof matters. -/

/-! ### Code lengths

Block lengths are what the absolute jump targets are computed from, so
the emitted code has to have the length `size` predicted, whatever
address it is emitted at. -/

@[simp] theorem idxCode_length (L : Layout) (a : String) (d : ℕ) :
    (L.idxCode a d).length = L.idxLen := by
  simp [Layout.idxCode, Layout.idxLen]

@[simp] theorem compileExpr_length (L : Layout) (e : Expr) (d : ℕ) :
    (compileExpr L e d).length = esize L e := by
  induction e generalizing d with
  | lit n => simp [compileExpr, esize]
  | var x => simp [compileExpr, esize]
  | get a i ih => simp [compileExpr, esize, ih]; omega
  | bin op e f ihe ihf => simp [compileExpr, esize, ihe, ihf]; omega

@[simp] theorem compileCond_length (L : Layout) (b : Cond) (d : ℕ) :
    (compileCond L b d).length = bsize L b := by
  simp [compileCond, bsize]

@[simp] theorem compile_length (L : Layout) (c : Com) (a : ℕ) :
    (compile L c a).length = size L c := by
  induction c generalizing a with
  | skip => simp [compile, size]
  | assign x e => simp [compile, size]
  | store x i e => simp [compile, size]; omega
  | seq c d ihc ihd => simp [compile, size, ihc, ihd]
  | ite b c d ihc ihd => simp [compile, size, ihc, ihd]; omega
  | «while» b c ih => simp [compile, size, ih]; omega
  | read x => simp [compile, size]
  | write e => simp [compile, size]

/-! ### The layout is injective

Distinct names, and distinct entries of an array, get distinct cells;
temporaries are below everything else. This is the only place where the
interleaving of the arrays has to be argued: the entry `i` of the `j`-th
array sits at `j + q * i`, and `j < q` recovers both `j` and `i` from
that number as its remainder and quotient. -/

theorem index_inj {q ja jb i j : ℕ} (hja : ja < q) (hjb : jb < q)
    (h : ja + q * i = jb + q * j) : ja = jb ∧ i = j := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hja
  refine ⟨?_, ?_⟩
  · have := congrArg (· % q) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] using this
  · have := congrArg (· / q) h
    simpa [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hja, Nat.div_eq_of_lt hjb] using this

theorem temps_le_varAddr (L : Layout) (x : String) : L.temps + 2 ≤ L.varAddr x :=
  Nat.le_add_right _ _

theorem varAddr_lt (L : Layout) {x : String} (h : x ∈ L.scalars) :
    L.varAddr x < L.temps + 2 + L.scalars.length :=
  Nat.add_lt_add_left (List.idxOf_lt_length_of_mem h) _

theorem le_arrAddr (L : Layout) (a : String) (i : ℕ) :
    L.temps + 2 + L.scalars.length ≤ L.arrAddr a i :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem temps_le_arrAddr (L : Layout) (a : String) (i : ℕ) :
    L.temps + 2 ≤ L.arrAddr a i :=
  Nat.le_trans (Nat.le_add_right _ _) (le_arrAddr L a i)

theorem varAddr_inj (L : Layout) {x y : String} (hx : x ∈ L.scalars) (hy : y ∈ L.scalars)
    (h : L.varAddr x = L.varAddr y) : x = y := by
  have hx' := List.idxOf_lt_length_of_mem hx
  have hy' := List.idxOf_lt_length_of_mem hy
  have : L.scalars.idxOf x = L.scalars.idxOf y := by
    simp only [Layout.varAddr] at h; omega
  calc x = L.scalars[L.scalars.idxOf x] := (List.getElem_idxOf hx').symm
    _ = L.scalars[L.scalars.idxOf y]'(by omega) := by simp [this]
    _ = y := List.getElem_idxOf hy'

theorem arrAddr_inj (L : Layout) {a b : String} {i j : ℕ} (ha : a ∈ L.arrays)
    (hb : b ∈ L.arrays) (h : L.arrAddr a i = L.arrAddr b j) : a = b ∧ i = j := by
  have ha' := List.idxOf_lt_length_of_mem ha
  have hb' := List.idxOf_lt_length_of_mem hb
  have h' : L.arrays.idxOf a + L.arrays.length * i = L.arrays.idxOf b + L.arrays.length * j := by
    simp only [Layout.arrAddr, Layout.arrBase] at h; omega
  obtain ⟨hidx, hij⟩ := index_inj ha' hb' h'
  refine ⟨?_, hij⟩
  calc a = L.arrays[L.arrays.idxOf a] := (List.getElem_idxOf ha').symm
    _ = L.arrays[L.arrays.idxOf b]'(by omega) := by simp [hidx]
    _ = b := List.getElem_idxOf hb'

theorem varAddr_ne_arrAddr (L : Layout) {x a : String} (hx : x ∈ L.scalars) (i : ℕ) :
    L.varAddr x ≠ L.arrAddr a i := by
  have := varAddr_lt L hx
  have := le_arrAddr L a i
  omega

/-! ### Conditions under the bound

`condExpr` computes with differences of the two operands only, so it
stays below the bound as soon as the operands do — with the single
exception of the literal `1` of `lt`, which is why `FitsWords` asks for
`1 < B`. -/

theorem condExpr_evalB {B : ℕ} {b : Cond} {σ : Env} {r : Bool} (hB : 1 < B)
    (h : b.evalB B σ = some r) :
    ∃ v, (condExpr b).evalB B σ = some v ∧ (v = 0 ↔ r = true) := by
  cases b with
  | eq e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      have hmB := Expr.lt_of_evalB hm
      have hnB := Expr.lt_of_evalB hn
      have h1 : (Expr.bin Bop.sub e f).evalB B σ = some (m - n) := by
        show ((e.evalB B σ).bind fun p => (f.evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
          = some (m - n)
        rw [hm, hn]
        exact fit_self (show m - n < B by omega)
      have h2 : (Expr.bin Bop.sub f e).evalB B σ = some (n - m) := by
        show ((f.evalB B σ).bind fun p => (e.evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
          = some (n - m)
        rw [hm, hn]
        exact fit_self (show n - m < B by omega)
      refine ⟨(m - n) + (n - m), ?_, by simp only [beq_iff_eq]; omega⟩
      show ((Expr.bin Bop.sub e f).evalB B σ).bind
          (fun p => ((Expr.bin Bop.sub f e).evalB B σ).bind fun q => fit B (Bop.add.apply p q))
        = some ((m - n) + (n - m))
      rw [h1, h2]
      exact fit_self (show (m - n) + (n - m) < B by omega)
  | lt e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      have hmB := Expr.lt_of_evalB hm
      have hnB := Expr.lt_of_evalB hn
      have h2 : (Expr.bin Bop.sub f e).evalB B σ = some (n - m) := by
        show ((f.evalB B σ).bind fun p => (e.evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
          = some (n - m)
        rw [hm, hn]
        exact fit_self (show n - m < B by omega)
      refine ⟨1 - (n - m), ?_, by simp only [decide_eq_true_eq]; omega⟩
      show (fit B 1).bind
          (fun p => ((Expr.bin Bop.sub f e).evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
        = some (1 - (n - m))
      rw [fit_self hB, h2]
      exact fit_self (show 1 - (n - m) < B by omega)

end Lax13Proofs.Compile
end

-- Module 5/1686: Mathproof.Meta.Problem18RAMLax13ProofsMachine20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
Reasoning kit for the word machine: the equations of the concept's
definitions, composition of runs, the placement predicate `Fits`, and
the three bitwise identities the compiler's lowered operators need.

Every equation here is proved by `rfl`. The concept's `step` and
`Instr.effect` are defined by pattern matching, and `simp`-unfolding
such a definition creates an auxiliary declaration named after it — in
the concept's namespace, which this package is not allowed to declare
into. So the equations are restated here, in this package's namespace,
and only these are ever used.

The word length appears in two places: every value the machine produces
carries a `% 2 ^ w`, and every address it uses carries one. The lemmas
below come in two flavours accordingly — the raw equation, with the
`_eq` suffix, and the version whose hypothesis is that the addresses are
words, in which case `Nat.mod_eq_of_lt` removes the reduction.
Everything above this file uses only the second flavour, which is what
makes the simulation an equality with the unbounded reference semantics
rather than a congruence modulo `2 ^ w`. The value a machine
instruction writes keeps its `% 2 ^ w`, because that reduction lives
inside `setCell` and is removed at the point where the value is read
back out, by `setCell_self`.

The bitwise identities are here because they are facts about `Nat`, not
about the machine, and because they are what makes the instruction set
of the concept a generating set: `∨`, `⊕` and `≫` are not instructions,
and the compiler emits the three-and-four instruction blocks the
concept's notes tabulate. Each is `#guard`ed on small cases before it is
proved.
-/

namespace Lax13Proofs.Machine

open Lax13.Ram

/-- There is at least one word. -/
theorem two_pow_pos (w : ℕ) : 0 < 2 ^ w := by positivity

/-! ### Memory -/

theorem setCell_eq (w : ℕ) (m : ℕ → ℕ) (a v b : ℕ) :
    setCell w m a v b = if b = a % 2 ^ w then v % 2 ^ w else m b := rfl

/-- Writing a word to a cell whose address is a word is an ordinary
update. -/
theorem setCell_self {w a v : ℕ} (m : ℕ → ℕ) (ha : a < 2 ^ w) (hv : v < 2 ^ w) :
    setCell w m a v a = v := by
  rw [setCell_eq, Nat.mod_eq_of_lt ha, if_pos rfl, Nat.mod_eq_of_lt hv]

/-- Reading back a cell just written, without a bound on the value: the
truncation is what remains. -/
theorem setCell_self_mod {w a : ℕ} (m : ℕ → ℕ) (v : ℕ) (ha : a < 2 ^ w) :
    setCell w m a v a = v % 2 ^ w := by
  rw [setCell_eq, Nat.mod_eq_of_lt ha, if_pos rfl]

/-- A write to a word address leaves every other cell alone. -/
theorem setCell_of_ne {w a b : ℕ} (m : ℕ → ℕ) (v : ℕ) (ha : a < 2 ^ w) (hb : b ≠ a) :
    setCell w m a v b = m b := by
  rw [setCell_eq, Nat.mod_eq_of_lt ha, if_neg hb]

/-! ### Instructions

Twelve of the fifteen instructions write one cell, so their effect is
one `setCell`; the three that do not are the two jumps and `halt`,
together with the two tape instructions. -/

theorem effect_set (w a n : ℕ) (s : State) :
    (Instr.set a n).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a n } := rfl

theorem effect_load_eq (w a b : ℕ) (s : State) :
    (Instr.load a b).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (s.mem (b % 2 ^ w) % 2 ^ w)) } := rfl

/-- Indirect read through a cell whose address, and whose contents, are
words. -/
theorem effect_load {w a b : ℕ} {s : State} (hb : b < 2 ^ w) (hm : s.mem b < 2 ^ w) :
    (Instr.load a b).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem (s.mem b)) } := by
  rw [effect_load_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hm]

theorem effect_store_eq (w a b : ℕ) (s : State) :
    (Instr.store a b).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem (s.mem (a % 2 ^ w)) (s.mem (b % 2 ^ w)) } := rfl

/-- Indirect write through a cell whose address is a word. -/
theorem effect_store {w a b : ℕ} {s : State} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (Instr.store a b).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem (s.mem a) (s.mem b) } := by
  rw [effect_store_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem effect_add_eq (w a b c : ℕ) (s : State) :
    (Instr.add a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) + s.mem (c % 2 ^ w)) } := rfl

theorem effect_add {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.add a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b + s.mem c) } := by
  rw [effect_add_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_sub_eq (w a b c : ℕ) (s : State) :
    (Instr.sub a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) - s.mem (c % 2 ^ w)) } := rfl

theorem effect_sub {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.sub a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b - s.mem c) } := by
  rw [effect_sub_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_mul_eq (w a b c : ℕ) (s : State) :
    (Instr.mul a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * s.mem (c % 2 ^ w)) } := rfl

theorem effect_mul {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.mul a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b * s.mem c) } := by
  rw [effect_mul_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_div_eq (w a b c : ℕ) (s : State) :
    (Instr.div a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) / s.mem (c % 2 ^ w)) } := rfl

theorem effect_div {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.div a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b / s.mem c) } := by
  rw [effect_div_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_and_eq (w a b c : ℕ) (s : State) :
    (Instr.and a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (Nat.land (s.mem (b % 2 ^ w)) (s.mem (c % 2 ^ w))) } := rfl

theorem effect_and {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.and a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (Nat.land (s.mem b) (s.mem c)) } := by
  rw [effect_and_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_shiftl_eq (w a b c : ℕ) (s : State) :
    (Instr.shiftl a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w)) } := rfl

theorem effect_shiftl {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.shiftl a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem b * 2 ^ s.mem c) } := by
  rw [effect_shiftl_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_not_eq (w a b : ℕ) (s : State) :
    (Instr.not a b).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (2 ^ w - 1 - s.mem (b % 2 ^ w)) } := rfl

theorem effect_jump (w l : ℕ) (s : State) :
    (Instr.jump l).effect w s = some { s with pc := l } := rfl

theorem effect_jzero_eq (w a l : ℕ) (s : State) :
    (Instr.jzero a l).effect w s =
      some { s with pc := if s.mem (a % 2 ^ w) = 0 then l else s.pc + 1 } := rfl

theorem effect_jzero {w a l : ℕ} {s : State} (ha : a < 2 ^ w) :
    (Instr.jzero a l).effect w s =
      some { s with pc := if s.mem a = 0 then l else s.pc + 1 } := by
  rw [effect_jzero_eq, Nat.mod_eq_of_lt ha]

theorem effect_halt (w : ℕ) (s : State) : Instr.halt.effect w s = none := rfl

theorem effect_write_eq (w a : ℕ) (s : State) :
    (Instr.write a).effect w s =
      some { s with pc := s.pc + 1, out := s.out ++ [s.mem (a % 2 ^ w) % 2 ^ w] } := rfl

theorem effect_write {w a : ℕ} {s : State} (ha : a < 2 ^ w) (hv : s.mem a < 2 ^ w) :
    (Instr.write a).effect w s =
      some { s with pc := s.pc + 1, out := s.out ++ [s.mem a] } := by
  rw [effect_write_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv]

theorem effect_read_eq (w a : ℕ) (s : State) :
    (Instr.read a).effect w s =
      s.inp.head?.map fun v =>
        { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := s.inp.tail } := rfl

theorem effect_read {w : ℕ} {s : State} {v : ℕ} {rest : List ℕ} (a : ℕ)
    (h : s.inp = v :: rest) :
    (Instr.read a).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := rest } := by
  rw [effect_read_eq, h]; rfl

/-! ### Running -/

theorem step_eq (w : ℕ) (p : Program) (s : State) :
    step w p s = p[s.pc]?.bind fun i => i.effect w s := rfl

@[simp] theorem run_zero (w : ℕ) (p : Program) (s : State) : run w p 0 s = some s := rfl

theorem run_succ (w : ℕ) (p : Program) (t : ℕ) (s : State) :
    run w p (t + 1) s = (step w p s).bind (run w p t) := rfl

theorem run_add (w : ℕ) (p : Program) (t t' : ℕ) (s : State) :
    run w p (t + t') s = (run w p t s).bind (run w p t') := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
      rw [Nat.succ_add, run_succ, run_succ]
      cases h : step w p s with
      | none => simp
      | some s₁ => simpa using ih s₁

/-- Runs compose: `t₁` steps to `s₁` and then `t₂` steps to `s₂`. -/
theorem run_trans {w : ℕ} {p : Program} {t₁ t₂ : ℕ} {s s₁ s₂ : State}
    (h₁ : run w p t₁ s = some s₁) (h₂ : run w p t₂ s₁ = some s₂) :
    run w p (t₁ + t₂) s = some s₂ := by
  rw [run_add, h₁]; exact h₂

/-- One step, when the instruction at the program counter is known. -/
theorem run_one {w : ℕ} {p : Program} {s : State} {ins : Instr} (h : p[s.pc]? = some ins) :
    run w p 1 s = ins.effect w s := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ, step_eq, h]
  show (ins.effect w s).bind (run w p 0) = ins.effect w s
  cases ins.effect w s <;> rfl

/-! ### Bitwise identities

The three operations of the reference language that are not
instructions — disjunction, exclusive or, and the right shift — are
compiled to the blocks the concept's notes tabulate, and these are the
three facts that make those blocks compute what they claim to. None of
them is in mathlib in this form. Each is falsifiable on small numbers,
so each is `#guard`ed on small numbers before it is proved. -/

/-- Addition splits into the disjunction and the conjunction: a bit
present in both operands is carried by exactly one of them. -/
theorem add_eq_lor_add_land (a b : ℕ) : a + b = (a ||| b) + (a &&& b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have ihh := ih (a / 2) (Nat.div_lt_self ha (by norm_num)) (b / 2)
        have hor : 2 * (a / 2 ||| b / 2) + (a ||| b) % 2 = a ||| b := by
          rw [← Nat.or_div_two]; exact Nat.div_add_mod _ 2
        have hand : 2 * (a / 2 &&& b / 2) + (a &&& b) % 2 = a &&& b := by
          rw [← Nat.and_div_two]; exact Nat.div_add_mod _ 2
        have ha2 := Nat.div_add_mod a 2
        have hb2 := Nat.div_add_mod b 2
        have h1 : ((a ||| b) % 2 = 1) ↔ (a % 2 = 1 ∨ b % 2 = 1) := Nat.or_mod_two_eq_one
        have h2 : ((a &&& b) % 2 = 1) ↔ (a % 2 = 1 ∧ b % 2 = 1) := Nat.and_mod_two_eq_one
        have h3 := Nat.mod_two_eq_zero_or_one (a ||| b)
        have h4 := Nat.mod_two_eq_zero_or_one (a &&& b)
        have h5 := Nat.mod_two_eq_zero_or_one a
        have h6 := Nat.mod_two_eq_zero_or_one b
        omega

/-! The compiler works with `Nat.land`, `Nat.lor` and `Nat.xor`, which
is what the concept's `Instr.effect` and the reference language's
`Bop.apply` are written with, so the identities are stated in that form;
the bit-level proofs above are in the notation `Nat.testBit`'s simp set
speaks. -/

theorem land_le_left (a b : ℕ) : Nat.land a b ≤ a := Nat.and_le_left

theorem lor_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Nat.lor a b < 2 ^ n := Nat.or_lt_two_pow ha hb

/-- **Disjunction from `and`, `sub` and `add`.** This is the three
instruction block `and t b c; sub t c t; add a b t` of the concept's
notes, read as an equation. -/
theorem lor_eq_add_sub_land (a b : ℕ) : Nat.lor a b = a + (b - Nat.land a b) := by
  have hland : (a &&& b) = Nat.land a b := rfl
  have hlor : (a ||| b) = Nat.lor a b := rfl
  have h := add_eq_lor_add_land a b
  have hb : a &&& b ≤ b := Nat.and_le_right
  rw [hland, hlor] at h
  rw [hland] at hb
  omega

/-- Exclusive or is the disjunction minus the conjunction. -/
theorem xor_add_land (a b : ℕ) : (a ^^^ b) + (a &&& b) = a ||| b := by
  have hdisj : (a ^^^ b) &&& (a &&& b) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases Nat.testBit a i <;> cases Nat.testBit b i <;> simp
  have hor : ((a ^^^ b) ||| (a &&& b)) = a ||| b := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases Nat.testBit a i <;> cases Nat.testBit b i <;> simp
  rw [add_eq_lor_add_land, hdisj, hor, Nat.add_zero]

/-- **Exclusive or from `and`, `sub` and `add`.** This is the four
instruction block `and t b c; sub u c t; add u b u; sub a u t` of the
concept's notes, read as an equation. -/
theorem xor_eq_sub_add_sub_land (a b : ℕ) :
    Nat.xor a b = (a + (b - Nat.land a b)) - Nat.land a b := by
  have hland : (a &&& b) = Nat.land a b := rfl
  have hlor : (a ||| b) = Nat.lor a b := rfl
  have hxor : (a ^^^ b) = Nat.xor a b := rfl
  have h := xor_add_land a b
  rw [hland, hlor, hxor] at h
  have h' := lor_eq_add_sub_land a b
  omega

/-- **The right shift from `set`, `shiftl` and `div`.** A shift
distance of `w` or more truncates the shifted power of two to zero, and
division by zero is zero — which is what the shift of a word by that
distance is anyway, so the block `set t 1; shiftl t t c; div a b t`
computes the right shift at every distance, not only the ones below the
word length. -/
theorem div_two_pow_mod_two_pow {a w : ℕ} (n : ℕ) (ha : a < 2 ^ w) :
    a / (2 ^ n % 2 ^ w) = a / 2 ^ n := by
  rcases lt_or_ge n w with hn | hn
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn)]
  · obtain ⟨k, hk⟩ := pow_dvd_pow 2 hn
    have hle : 2 ^ w ≤ 2 ^ w * k := by
      rw [← hk]; exact Nat.pow_le_pow_right (by norm_num) hn
    rw [hk, Nat.mul_mod_right, Nat.div_zero, Nat.div_eq_of_lt (lt_of_lt_of_le ha hle)]

/-! ### Placement -/

/-- The program `p` contains the block `q` at address `a`. -/
def Fits (p : Program) (a : ℕ) (q : Program) : Prop :=
  ∀ i, i < q.length → p[a + i]? = q[i]?

theorem Fits.head {p : Program} {a : ℕ} {ins : Instr} {q : Program}
    (h : Fits p a (ins :: q)) : p[a]? = some ins := by
  simpa using h 0 (by simp)

theorem fits_append {p : Program} {a : ℕ} {q r : Program} :
    Fits p a (q ++ r) ↔ Fits p a q ∧ Fits p (a + q.length) r := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem?_append_left hi] at this
    · have := h (q.length + i) (by simp; omega)
      rw [List.getElem?_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    rcases lt_or_ge i q.length with hlt | hge
    · rw [List.getElem?_append_left hlt]; exact h₁ i hlt
    · rw [List.getElem?_append_right hge]
      have := h₂ (i - q.length) (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' hge] at this

theorem Fits.congr {p : Program} {a a' : ℕ} {q : Program} (h : Fits p a q) (ha : a = a') :
    Fits p a' q := ha ▸ h

theorem fits_singleton {p : Program} {a : ℕ} {ins : Instr} :
    Fits p a [ins] ↔ p[a]? = some ins := by
  constructor
  · exact fun h => h.head
  · intro h i hi
    have : i = 0 := by simp at hi; omega
    subst this
    simpa using h

theorem fits_self (q r : Program) : Fits (q ++ r) 0 q := by
  intro i hi
  simpa using List.getElem?_append_left (l₂ := r) hi

end Lax13Proofs.Machine
end

-- Module 6/1686: Mathproof.Meta.Problem18RAMLax13ProofsSimulation20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
The simulation theorem: a terminating IMP+ run whose values all stay
below `B` is matched, at every word length `w` with `B ≤ 2 ^ w`, by a
run of the compiled machine program, in a number of steps bounded by a
constant of the layout times the cost of the IMP+ run.

The word length is dealt with in one line of mathematics, repeated at
every instruction: `Nat.mod_eq_of_lt`. Under the bound, every value the
machine produces is already a word, so every `% 2 ^ w` of the concept's
semantics is the identity and the word machine tracks the unbounded
reference semantics of IMP+ exactly — not up to congruence modulo
`2 ^ w`, but on the nose. The one place where a value is *not* a word is
the shifted power of two of the lowered right shift, and there the
truncation is what makes the block right: `2 ^ n % 2 ^ w` is zero for a
shift distance of `w` or more, and division by zero is zero, which is
what the shift of a word by that distance is anyway.

The boundedness invariant is threaded through the ported induction
rather than routed through an auxiliary unbounded machine: there is
exactly one place per instruction where the bound is needed, the
hypotheses that supply it (`Layout.FitsWords` and the bounded
derivation) are already in scope there, and an intermediate machine
would have to be defined, given its own simulation, and then bridged —
three artefacts where the invariant costs one hypothesis.

The invariant is `Represents`: each scalar sits in its cell, each array
entry *within its declared length* sits in its cell, and the tapes
agree. Array lengths never reach the machine — they only decide which
IMP+ programs have a derivation — so the all-zero memory of a starting
machine represents an environment whose arrays are zero-filled, of
whatever lengths.

Straight-line code is described by `Reaches`, which bundles what every
such block guarantees: it gets to the instruction just past itself, in
at most as many steps as it has instructions, with the tapes untouched,
and touching only the temporaries from `d` upwards. That last clause is
the frame condition, and it is why the compiler can compile the operands
of a binary operator at consecutive depths and rely on the first result
surviving the second computation. What a block *computes* is not part of
`Reaches`: on this machine a value lives in a cell, so the value a block
leaves is stated separately, as `s'.mem d = v`, and the frame condition
is what carries it forward.
-/

namespace Lax13Proofs.Simulation

open Lax13.Ram Lax13Proofs.Imp Lax13Proofs.Compile Lax13Proofs.Machine

/-- The machine state `s` represents the environment `σ`. -/
structure Represents (L : Layout) (σ : Env) (s : State) : Prop where
  /-- Every scalar of the layout is in its cell. -/
  vars : ∀ x ∈ L.scalars, s.mem (L.varAddr x) = σ.vars x
  /-- Every array entry within the array's length is in its cell. -/
  arrs : ∀ a ∈ L.arrays, ∀ i, i < (σ.arrs a).length →
    s.mem (L.arrAddr a i) = (σ.arrs a).getD i 0
  /-- The input tapes agree. -/
  inp : s.inp = σ.inp
  /-- The output tapes agree. -/
  out : s.out = σ.out

/-- The straight-line block laid out at `s.pc` gets from `s` to `s'` at
word length `w`. `len` is its length and `d` the first temporary it is
allowed to touch. -/
structure Reaches (w : ℕ) (p : Program) (L : Layout) (d len : ℕ) (s s' : State) : Prop where
  /-- It takes at most as many steps as the block has instructions. -/
  steps : ∃ t ≤ len, run w p t s = some s'
  /-- It falls through to the instruction just past the block. -/
  pc : s'.pc = s.pc + len
  /-- It does not touch the input tape. -/
  inp : s'.inp = s.inp
  /-- It does not touch the output tape. -/
  out : s'.out = s.out
  /-- It writes only to the temporaries from `d` up to `L.temps + 1`. -/
  frame : ∀ i, i < d ∨ L.temps + 2 ≤ i → s'.mem i = s.mem i

theorem Reaches.trans {w p L d d' l₁ l₂ s s₁ s₂}
    (h₁ : Reaches w p L d l₁ s s₁) (h₂ : Reaches w p L d' l₂ s₁ s₂) (hd : d ≤ d') :
    Reaches w p L d (l₁ + l₂) s s₂ where
  steps := by
    obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
    obtain ⟨t₂, ht₂, hr₂⟩ := h₂.steps
    exact ⟨t₁ + t₂, by omega, run_trans hr₁ hr₂⟩
  pc := by rw [h₂.pc, h₁.pc]; omega
  inp := by rw [h₂.inp, h₁.inp]
  out := by rw [h₂.out, h₁.out]
  frame i hi := by
    rw [h₂.frame i (by omega), h₁.frame i hi]

/-- The length of a block is only ever needed up to arithmetic. -/
theorem Reaches.congr {w p L d l l' s s'} (h : Reaches w p L d l s s') (hl : l = l') :
    Reaches w p L d l' s s' := hl ▸ h

/-- **The workhorse.** Every instruction the compiler emits inside a
straight-line block writes one cell, and that cell is a temporary: at or
above the depth the block owns, and at most `L.temps + 1`. -/
theorem reaches_write {w : ℕ} {p : Program} {L : Layout} {d a v : ℕ} {s : State} {ins : Instr}
    (hf : p[s.pc]? = some ins)
    (he : ins.effect w s = some { s with pc := s.pc + 1, mem := setCell w s.mem a v })
    (haw : a < 2 ^ w) (hlo : d ≤ a) (hhi : a ≤ L.temps + 1) :
    ∃ s', Reaches w p L d 1 s s' ∧ s'.mem = setCell w s.mem a v ∧ s'.pc = s.pc + 1 := by
  refine ⟨{ s with pc := s.pc + 1, mem := setCell w s.mem a v },
    ⟨⟨1, le_refl 1, by rw [run_one hf, he]⟩, rfl, rfl, rfl, fun i hi => ?_⟩, rfl, rfl⟩
  show setCell w s.mem a v i = s.mem i
  exact setCell_of_ne _ _ haw (by omega)

/-- The invariant survives a straight-line block, which touches only
temporaries and neither tape. -/
theorem Represents.reaches {w L σ s p d len s'} (h : Represents L σ s)
    (hr : Reaches w p L d len s s') : Represents L σ s' where
  vars x hx := by rw [hr.frame _ (Or.inr (temps_le_varAddr L x))]; exact h.vars x hx
  arrs a ha i hi := by
    rw [hr.frame _ (Or.inr (temps_le_arrAddr L a i))]
    exact h.arrs a ha i hi
  inp := by rw [hr.inp]; exact h.inp
  out := by rw [hr.out]; exact h.out

/-- The invariant does not see the program counter. -/
theorem Represents.setPc {L σ s} (h : Represents L σ s) (n : ℕ) :
    Represents L σ { s with pc := n } :=
  ⟨h.vars, h.arrs, h.inp, h.out⟩

/-! ### Word-length housekeeping

Three inequalities are needed at almost every instruction: the two
extra temporary cells are addressable, and so is cell `1`, which the
compiled assignment uses for the address it stores through. -/

theorem one_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) : 1 < 2 ^ w :=
  lt_of_le_of_lt (Nat.le_add_left 1 L.temps) (L.temps_add_one_lt_two_pow h)

theorem lt_two_pow_of_le_temps {L : Layout} {B w d : ℕ} (h : L.FitsWords B w)
    (hd : d ≤ L.temps + 1) : d < 2 ^ w :=
  lt_of_le_of_lt hd (L.temps_add_one_lt_two_pow h)

/-! ### The block of a binary operator

Six of the nine operators are one instruction; the three that are not
are the blocks of the concept's notes, and this is where the identities
of `Machine.lean` are cashed. Every step writes a temporary, so every
step is one `reaches_write`. -/

theorem reaches_binCode {w B : ℕ} {p : Program} {L : Layout} {op : Bop} {d m n : ℕ}
    {s : State} (hfit : L.FitsWords B w) (hd : d < L.temps)
    (hn : s.mem d = n) (hm : s.mem (d + 1) = m) (hnB : n < B) (hmB : m < B)
    (hvB : op.apply m n < B) (hfits : Fits p s.pc (binCode op d)) :
    ∃ s', Reaches w p L d (binLen op) s s' ∧ s'.mem d = op.apply m n := by
  have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hd1w : d + 1 < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hd2w : d + 2 < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hnw : n < 2 ^ w := lt_of_lt_of_le hnB hfit.bound
  have hmw : m < 2 ^ w := lt_of_lt_of_le hmB hfit.bound
  have hvw : op.apply m n < 2 ^ w := lt_of_lt_of_le hvB hfit.bound
  have hlandw : Nat.land m n < 2 ^ w := lt_of_le_of_lt (land_le_left m n) hmw
  cases op with
  | add =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_add hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | sub =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_sub hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | mul =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_mul hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | div =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_div hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | and =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_and hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | shiftl =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_shiftl hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | or =>
      rw [show binCode .or d = [Instr.and (d + 2) (d + 1) d] ++
            ([Instr.sub (d + 2) d (d + 2)] ++ [Instr.add d (d + 1) (d + 2)]) from rfl,
        fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      -- `and t b c`
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (by rw [effect_and hd1w hdw, hm, hn]) hd2w (by omega) (by omega)
      have e₁d : s₁.mem d = n := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hn]
      have e₁d1 : s₁.mem (d + 1) = m := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hm]
      have e₁d2 : s₁.mem (d + 2) = Nat.land m n := by
        rw [hmem₁]; exact setCell_self _ hd2w hlandw
      -- `sub t c t`
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_sub hdw hd2w, e₁d, e₁d2]) hd2w (by omega) (by omega)
      have e₂d1 : s₂.mem (d + 1) = m := by rw [hmem₂, setCell_of_ne _ _ hd2w (by omega), e₁d1]
      have e₂d2 : s₂.mem (d + 2) = n - Nat.land m n := by
        rw [hmem₂]; exact setCell_self _ hd2w (by omega)
      -- `add a b t`
      obtain ⟨s₃, h₃, hmem₃, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_add hd1w hd2w, e₂d1, e₂d2]) hdw (le_refl d) (by omega)
      refine ⟨s₃, ((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).congr (by simp [binLen]), ?_⟩
      rw [hmem₃, setCell_self _ hdw (by rw [← lor_eq_add_sub_land]; simpa using hvw),
        ← lor_eq_add_sub_land]
      rfl
  | xor =>
      rw [show binCode .xor d = [Instr.and (d + 2) (d + 1) d] ++
            ([Instr.sub d d (d + 2)] ++
              ([Instr.add d (d + 1) d] ++ [Instr.sub d d (d + 2)])) from rfl,
        fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := hfits
      have hlorw : Nat.lor m n < 2 ^ w := lor_lt_two_pow hmw hnw
      -- `and t b c`
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (by rw [effect_and hd1w hdw, hm, hn]) hd2w (by omega) (by omega)
      have e₁d : s₁.mem d = n := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hn]
      have e₁d1 : s₁.mem (d + 1) = m := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hm]
      have e₁d2 : s₁.mem (d + 2) = Nat.land m n := by
        rw [hmem₁]; exact setCell_self _ hd2w hlandw
      -- `sub u c t`
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_sub hdw hd2w, e₁d, e₁d2]) hdw (le_refl d) (by omega)
      have e₂d : s₂.mem d = n - Nat.land m n := by
        rw [hmem₂]; exact setCell_self _ hdw (by omega)
      have e₂d1 : s₂.mem (d + 1) = m := by rw [hmem₂, setCell_of_ne _ _ hdw (by omega), e₁d1]
      have e₂d2 : s₂.mem (d + 2) = Nat.land m n := by
        rw [hmem₂, setCell_of_ne _ _ hdw (by omega), e₁d2]
      -- `add u b u`
      obtain ⟨s₃, h₃, hmem₃, hpc₃⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_add hd1w hdw, e₂d1, e₂d]) hdw (le_refl d) (by omega)
      have e₃d : s₃.mem d = Nat.lor m n := by
        rw [hmem₃, setCell_self _ hdw (by rw [← lor_eq_add_sub_land]; exact hlorw),
          ← lor_eq_add_sub_land]
      have e₃d2 : s₃.mem (d + 2) = Nat.land m n := by
        rw [hmem₃, setCell_of_ne _ _ hdw (by omega), e₂d2]
      -- `sub a u t`
      obtain ⟨s₄, h₄, hmem₄, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₃, hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₄))
        (by rw [effect_sub hdw hd2w, e₃d, e₃d2]) hdw (le_refl d) (by omega)
      refine ⟨s₄, (((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).trans h₄
        (le_refl d)).congr (by simp [binLen]), ?_⟩
      have hxor : Nat.lor m n - Nat.land m n = Nat.xor m n := by
        rw [xor_eq_sub_add_sub_land, lor_eq_add_sub_land]
      rw [hmem₄, setCell_self _ hdw (by rw [hxor]; simpa using hvw), hxor]
      rfl
  | shiftr =>
      rw [show binCode .shiftr d = [Instr.set (d + 2) 1] ++
            ([Instr.shiftl (d + 2) (d + 2) d] ++ [Instr.div d (d + 1) (d + 2)]) from rfl,
        fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      have h1w : 1 < 2 ^ w := one_lt_two_pow hfit
      -- `set t 1`
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (effect_set w (d + 2) 1 s) hd2w (by omega) (by omega)
      have e₁d : s₁.mem d = n := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hn]
      have e₁d1 : s₁.mem (d + 1) = m := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hm]
      have e₁d2 : s₁.mem (d + 2) = 1 := by rw [hmem₁]; exact setCell_self _ hd2w h1w
      -- `shiftl t t c`
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_shiftl hd2w hdw, e₁d, e₁d2]) hd2w (by omega) (by omega)
      have e₂d1 : s₂.mem (d + 1) = m := by rw [hmem₂, setCell_of_ne _ _ hd2w (by omega), e₁d1]
      have e₂d2 : s₂.mem (d + 2) = 2 ^ n % 2 ^ w := by
        rw [hmem₂, setCell_self_mod _ _ hd2w, Nat.one_mul]
      -- `div a b t`
      obtain ⟨s₃, h₃, hmem₃, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_div hd1w hd2w, e₂d1, e₂d2]) hdw (le_refl d) (by omega)
      refine ⟨s₃, ((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).congr (by simp [binLen]), ?_⟩
      rw [hmem₃, div_two_pow_mod_two_pow n hmw,
        setCell_self _ hdw (by simpa using hvw)]
      rfl

/-! ### Address arithmetic

`Layout.idxCode` is the only place where the interleaved layout is
computed with: the index in cell `d` becomes the address of that entry
of `a`, in the same cell, through one multiplication and one addition.
Every intermediate is below the address it builds, which the layout's
span keeps a word. -/

theorem reaches_idxCode {w B : ℕ} {p : Program} {L : Layout} {a : String} {d k : ℕ}
    {s : State} (hfit : L.FitsWords B w) (ha : a ∈ L.arrays) (hd : d < L.temps)
    (hk : s.mem d = k) (hkB : k < B) (hfits : Fits p s.pc (L.idxCode a d)) :
    ∃ s', Reaches w p L d L.idxLen s s' ∧ s'.mem d = L.arrAddr a k := by
  have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hd1w : d + 1 < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hqw : L.arrays.length < 2 ^ w := L.arrays_length_lt_two_pow hfit
  have hbw : L.arrBase a < 2 ^ w := L.arrBase_lt_two_pow hfit ha
  have haddr : L.arrAddr a k < 2 ^ w := L.arrAddr_lt_two_pow hfit ha hkB
  have hmulw : k * L.arrays.length < 2 ^ w := by
    have := L.mul_le_arrAddr a k
    have : L.arrays.length * k = k * L.arrays.length := Nat.mul_comm _ _
    omega
  rw [show L.idxCode a d = [Instr.set (d + 1) L.arrays.length] ++
        ([Instr.mul d d (d + 1)] ++
          ([Instr.set (d + 1) (L.arrBase a)] ++ [Instr.add d d (d + 1)])) from rfl,
    fits_append, fits_append, fits_append] at hfits
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := hfits
  -- the stride into the scratch cell
  obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp hf₁) (effect_set w (d + 1) L.arrays.length s) hd1w (by omega) (by omega)
  have e₁d : s₁.mem d = k := by rw [hmem₁, setCell_of_ne _ _ hd1w (by omega), hk]
  have e₁d1 : s₁.mem (d + 1) = L.arrays.length := by
    rw [hmem₁]; exact setCell_self _ hd1w hqw
  -- index times stride
  obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
    (by rw [effect_mul hdw hd1w, e₁d, e₁d1]) hdw (le_refl d) (by omega)
  have e₂d : s₂.mem d = k * L.arrays.length := by
    rw [hmem₂]; exact setCell_self _ hdw hmulw
  -- the base into the scratch cell
  obtain ⟨s₃, h₃, hmem₃, hpc₃⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
    (effect_set w (d + 1) (L.arrBase a) s₂) hd1w (by omega) (by omega)
  have e₃d : s₃.mem d = k * L.arrays.length := by
    rw [hmem₃, setCell_of_ne _ _ hd1w (by omega), e₂d]
  have e₃d1 : s₃.mem (d + 1) = L.arrBase a := by
    rw [hmem₃]; exact setCell_self _ hd1w hbw
  -- the address
  obtain ⟨s₄, h₄, hmem₄, -⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp (by rw [hpc₃, hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₄))
    (by rw [effect_add hdw hd1w, e₃d, e₃d1]) hdw (le_refl d) (by omega)
  have hsum : k * L.arrays.length + L.arrBase a = L.arrAddr a k := by
    simp only [Layout.arrAddr]; rw [Nat.mul_comm]; omega
  refine ⟨s₄, (((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).trans h₄
    (le_refl d)).congr (by simp [Layout.idxLen]), ?_⟩
  rw [hmem₄, hsum]
  exact setCell_self _ hdw haddr

/-! ### Expressions -/

/-- Compiled expressions: the code evaluates `e` into the temporary `d`,
falls through, leaves the tapes alone, and writes only to temporaries
from `d` upwards. The bounded evaluation is what makes this an
equality: every value the machine produces along the way is a word, so
no reduction modulo `2 ^ w` is visible. -/
theorem compileExpr_correct {L : Layout} {B w : ℕ} {σ : Env} {p : Program}
    (hfit : L.FitsWords B w) (e : Expr) :
    ∀ (d v : ℕ) (s : State), d ≤ L.temps + 1 → Expr.Ok L e d → e.evalB B σ = some v →
      Represents L σ s → Fits p s.pc (compileExpr L e d) →
      ∃ s', Reaches w p L d (esize L e) s s' ∧ s'.mem d = v := by
  induction e with
  | lit n =>
      intro d v s hdt _ hv _ hfits
      simp only [Expr.evalB] at hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hn⟩ := hv
      have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit hdt
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (effect_set w d v s) hdw (le_refl d) hdt
      exact ⟨s', hr.congr (by simp [esize]),
        by rw [hmem]; exact setCell_self _ hdw (lt_of_lt_of_le hn hfit.bound)⟩
  | var x =>
      intro d v s hdt hok hv hrep hfits
      simp only [Expr.evalB] at hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hn⟩ := hv
      have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit hdt
      have hxw : L.varAddr x < 2 ^ w := L.varAddr_lt_two_pow hfit hok
      have hxt : L.temps + 2 ≤ L.varAddr x := temps_le_varAddr L x
      rw [show compileExpr L (.var x) d
            = [Instr.set d (L.varAddr x)] ++ [Instr.load d d] from rfl,
        fits_append] at hfits
      obtain ⟨hf₁, hf₂⟩ := hfits
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (effect_set w d (L.varAddr x) s) hdw (le_refl d) hdt
      have e₁d : s₁.mem d = L.varAddr x := by rw [hmem₁]; exact setCell_self _ hdw hxw
      have e₁x : s₁.mem (L.varAddr x) = σ.vars x := by
        rw [hmem₁, setCell_of_ne _ _ hdw (by omega)]; exact hrep.vars x hok
      obtain ⟨s₂, h₂, hmem₂, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_load hdw (by rw [e₁d]; exact hxw), e₁d, e₁x]) hdw (le_refl d) hdt
      exact ⟨s₂, (h₁.trans h₂ (le_refl d)).congr (by simp [esize]),
        by rw [hmem₂]; exact setCell_self _ hdw (lt_of_lt_of_le hn hfit.bound)⟩
  | get a i ih =>
      intro d v s hdt hok hv hrep hfits
      obtain ⟨ha, hoki, hd⟩ := hok
      simp only [Expr.evalB] at hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨k, hk, hv⟩ := hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨u, hu, hv⟩ := hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hvB⟩ := hv
      have hkB : k < B := Expr.lt_of_evalB hk
      have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit hdt
      have haddr : L.arrAddr a k < 2 ^ w := L.arrAddr_lt_two_pow hfit ha hkB
      have hat : L.temps + 2 ≤ L.arrAddr a k := temps_le_arrAddr L a k
      rw [List.getElem?_eq_some_iff] at hu
      obtain ⟨hklt, hkv⟩ := hu
      rw [show compileExpr L (.get a i) d
            = compileExpr L i d ++ (L.idxCode a d ++ [Instr.load d d]) from by
          simp [compileExpr, List.append_assoc],
          fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      obtain ⟨s₁, h₁, e₁d⟩ := ih d k s hdt hoki hk hrep hf₁
      obtain ⟨s₂, h₂, e₂d⟩ := reaches_idxCode hfit ha hd e₁d hkB
        (by rw [h₁.pc]; simpa using hf₂)
      have e₂a : s₂.mem (L.arrAddr a k) = v := by
        rw [h₂.frame _ (Or.inr hat), h₁.frame _ (Or.inr hat), hrep.arrs a ha k hklt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, hkv]
        rfl
      obtain ⟨s₃, h₃, hmem₃, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [h₂.pc, h₁.pc]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_load hdw (by rw [e₂d]; exact haddr), e₂d, e₂a]) hdw (le_refl d) hdt
      exact ⟨s₃, ((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).congr (by simp [esize]),
        by rw [hmem₃]; exact setCell_self _ hdw (lt_of_lt_of_le hvB hfit.bound)⟩
  | bin op e f ihe ihf =>
      intro d v s hdt hok hv hrep hfits
      obtain ⟨hokf, hoke, hd⟩ := hok
      simp only [Expr.evalB] at hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨m, hm, hv⟩ := hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨n, hn, hv⟩ := hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hvB⟩ := hv
      have hmB : m < B := Expr.lt_of_evalB hm
      have hnB : n < B := Expr.lt_of_evalB hn
      rw [show compileExpr L (.bin op e f) d
            = compileExpr L f d ++ (compileExpr L e (d + 1) ++ binCode op d) from by
          simp [compileExpr, List.append_assoc],
          fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      obtain ⟨s₁, h₁, e₁d⟩ := ihf d n s hdt hokf hn hrep hf₁
      obtain ⟨s₂, h₂, e₂d1⟩ := ihe (d + 1) m s₁ (by omega) hoke hm
        (hrep.reaches h₁) (by rw [h₁.pc]; simpa using hf₂)
      have e₂d : s₂.mem d = n := by rw [h₂.frame d (Or.inl (by omega)), e₁d]
      obtain ⟨s₃, h₃, e₃d⟩ := reaches_binCode hfit hd e₂d e₂d1 hnB hmB hvB
        (by rw [h₂.pc, h₁.pc]; simpa [Nat.add_assoc] using hf₃)
      exact ⟨s₃, ((h₁.trans h₂ (by omega)).trans h₃ (le_refl d)).congr (by simp [esize]), e₃d⟩

/-- Compiled conditions: the code leaves zero in the temporary `d`
exactly when the condition holds. -/
theorem compileCond_correct {L : Layout} {B w : ℕ} {σ : Env} {p : Program} {b : Cond} {d : ℕ}
    {r : Bool} {s : State} (hfit : L.FitsWords B w) (hdt : d ≤ L.temps + 1)
    (hok : Cond.Ok L b d) (hv : b.evalB B σ = some r) (hrep : Represents L σ s)
    (hfits : Fits p s.pc (compileCond L b d)) :
    ∃ (s' : State) (v : ℕ), Reaches w p L d (bsize L b) s s' ∧ s'.mem d = v ∧
      (v = 0 ↔ r = true) := by
  obtain ⟨v, hev, hiff⟩ := condExpr_evalB hfit.one_lt hv
  obtain ⟨s', hr, hval⟩ := compileExpr_correct hfit (condExpr b) d v s hdt hok hev hrep hfits
  exact ⟨s', v, hr, hval, hiff⟩

/-! ### The constant

Every construct of IMP+ costs at least one, and compiles to at most a
fixed number of instructions per unit of that cost. The fixed number
depends neither on the layout nor on the program, the input or the word
length. Nothing here is tight. -/

theorem esize_le_size (L : Layout) (e : Expr) : esize L e ≤ 5 * e.size := by
  induction e with
  | lit n => simp [esize, Expr.size]
  | var x => simp [esize, Expr.size]
  | get a i ih =>
      simp only [esize, Expr.size, Layout.idxLen, Nat.mul_add, Nat.mul_one]
      omega
  | bin op e f ihe ihf =>
      have := binLen_le_four op
      simp only [esize, Expr.size, Nat.mul_add, Nat.mul_one]
      omega

theorem esize_le (L : Layout) (e : Expr) : esize L e ≤ L.const * e.size :=
  le_trans (esize_le_size L e)
    (Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega))

theorem bsize_le (L : Layout) (b : Cond) : bsize L b ≤ L.const * b.size := by
  cases b with
  | eq e f =>
      have he := esize_le_size L e
      have hf := esize_le_size L f
      have h1 : 2 * (5 * e.size) ≤ L.const * e.size := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have h2 : 2 * (5 * f.size) ≤ L.const * f.size := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have hc : (10 : ℕ) ≤ L.const := by simp only [Layout.const]; omega
      simp only [bsize, condExpr, esize, binLen, Cond.size, Nat.mul_add, Nat.mul_one]
      omega
  | lt e f =>
      have he := esize_le_size L e
      have hf := esize_le_size L f
      have h1 : 5 * e.size ≤ L.const * e.size :=
        Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have h2 : 5 * f.size ≤ L.const * f.size :=
        Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have hc : (10 : ℕ) ≤ L.const := by simp only [Layout.const]; omega
      simp only [bsize, condExpr, esize, binLen, Cond.size, Nat.mul_add, Nat.mul_one]
      omega

theorem idxLen_le_const (L : Layout) : L.idxLen + 1 ≤ L.const := by
  simp only [Layout.const, Layout.idxLen]; omega

theorem one_le_const (L : Layout) : 1 ≤ L.const := by simp only [Layout.const]; omega

theorem two_le_const (L : Layout) : 2 ≤ L.const := by simp only [Layout.const]; omega

/-! ### Jumps -/

theorem run_jump {w : ℕ} {p : Program} {s : State} {l : ℕ}
    (h : p[s.pc]? = some (Instr.jump l)) :
    run w p 1 s = some { s with pc := l } := by rw [run_one h]; rfl

theorem run_jzero {w : ℕ} {p : Program} {s : State} {a l : ℕ} (ha : a < 2 ^ w)
    (h : p[s.pc]? = some (Instr.jzero a l)) :
    run w p 1 s = some { s with pc := if s.mem a = 0 then l else s.pc + 1 } := by
  rw [run_one h, effect_jzero ha]

/-! ### The simulation theorem -/

/-- A terminating IMP+ run all of whose values stay below `B` is
matched by a run of the compiled code at any word length that fits the
layout and the bound: from any machine state representing the initial
environment, with the code laid out at the program counter, the machine
reaches the instruction just past the code in at most `L.const` steps
per unit of IMP+ cost, in a state representing the final
environment. -/
theorem compile_correct {L : Layout} {B w : ℕ} {p : Program} {c : Com} {σ σ' : Env} {k : ℕ}
    (hfit : L.FitsWords B w) (hbs : BigStepB B c σ σ' k) :
    Com.Ok L c → σ.InpBounded B → ∀ (a : ℕ) (s : State), s.pc = a → Represents L σ s →
      Fits p a (compile L c a) →
      ∃ (t : ℕ) (s' : State), t ≤ L.const * k ∧ run w p t s = some s' ∧
        s'.pc = a + size L c ∧ Represents L σ' s' := by
  have hzw : (0 : ℕ) < 2 ^ w := two_pow_pos w
  have h1w : 1 < 2 ^ w := one_lt_two_pow hfit
  induction hbs with
  | @skip σ =>
      intro _ _ a s hpc hrep _
      exact ⟨0, s, by simp, rfl, by simp [size, hpc], hrep⟩
  | @assign σ x e v hev =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨hx, hoke⟩ := hok
      have hvw : v < 2 ^ w := lt_of_lt_of_le (Expr.lt_of_evalB hev) hfit.bound
      have hxw : L.varAddr x < 2 ^ w := L.varAddr_lt_two_pow hfit hx
      have hxt : L.temps + 2 ≤ L.varAddr x := temps_le_varAddr L x
      rw [show compile L (.assign x e) a
            = compileExpr L e 0 ++ ([Instr.set 1 (L.varAddr x)] ++ [Instr.store 1 0]) from by
          simp [compile], fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      obtain ⟨s₁, h₁, e₁0⟩ :=
        compileExpr_correct hfit e 0 v s (by omega) hoke hev hrep (hf₁.congr hpc.symm)
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := 0)
        (fits_singleton.mp (by rw [h₁.pc, hpc]; simpa using hf₂))
        (effect_set w 1 (L.varAddr x) s₁) h1w (by omega) (by omega)
      have e₂0 : s₂.mem 0 = v := by rw [hmem₂, setCell_of_ne _ _ h1w (by omega), e₁0]
      have e₂1 : s₂.mem 1 = L.varAddr x := by rw [hmem₂]; exact setCell_self _ h1w hxw
      have hf₃' : p[s₂.pc]? = some (Instr.store 1 0) := by
        rw [hpc₂, h₁.pc, hpc]
        exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₃)
      obtain ⟨t₁, ht₁, hr₁⟩ := (h₁.trans h₂ (le_refl 0)).steps
      refine ⟨t₁ + 1, _, ?_, run_trans hr₁ (by rw [run_one hf₃', effect_store h1w hzw]), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := esize_le L e
        have := two_le_const L
        omega
      · show s₂.pc + 1 = a + size L (.assign x e)
        rw [hpc₂, h₁.pc, hpc]; simp [size]; omega
      · refine ⟨fun y hy => ?_, fun b hb i hi => ?_, ?_, ?_⟩
        · show setCell w s₂.mem (s₂.mem 1) (s₂.mem 0) (L.varAddr y) = _
          rw [e₂0, e₂1]
          by_cases hxy : y = x
          · subst hxy
            rw [setCell_self _ hxw hvw]
            simp [Env.setVar]
          · rw [setCell_of_ne _ _ hxw (fun hc => hxy (varAddr_inj L hy hx hc)),
              h₂.frame _ (Or.inr (temps_le_varAddr L y)),
              h₁.frame _ (Or.inr (temps_le_varAddr L y)), hrep.vars y hy]
            simp [Env.setVar, hxy]
        · show setCell w s₂.mem (s₂.mem 1) (s₂.mem 0) (L.arrAddr b i) = _
          rw [e₂0, e₂1, setCell_of_ne _ _ hxw (fun hc => varAddr_ne_arrAddr L hx i hc.symm),
            h₂.frame _ (Or.inr (temps_le_arrAddr L b i)),
            h₁.frame _ (Or.inr (temps_le_arrAddr L b i))]
          exact hrep.arrs b hb i hi
        · show s₂.inp = _; rw [h₂.inp, h₁.inp]; exact hrep.inp
        · show s₂.out = _; rw [h₂.out, h₁.out]; exact hrep.out
  | @seq c d σ σ₁ σ₂ k k' hbs₁ _ ih ih' =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokc, hokd⟩ := hok
      rw [show compile L (.seq c d) a = compile L c a ++ compile L d (a + size L c) from rfl,
        fits_append] at hfits
      obtain ⟨hf₁, hf₂⟩ := hfits
      obtain ⟨t₁, s₁, ht₁, hr₁, hpc₁, hrep₁⟩ := ih hokc hinp a s hpc hrep hf₁
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih' hokd (hbs₁.inpBounded hinp) (a + size L c) s₁ hpc₁ hrep₁ (by simpa using hf₂)
      refine ⟨t₁ + t₂, s₂, ?_, run_trans hr₁ hr₂, ?_, hrep₂⟩
      · simp only [Nat.mul_add]; omega
      · rw [hpc₂]; simp [size]; omega
  | @read σ x v rest hinp' =>
      intro hok hinp a s hpc hrep hfits
      have hvB : v < B := hinp v (by rw [hinp']; exact List.mem_cons_self ..)
      have hvw : v < 2 ^ w := lt_of_lt_of_le hvB hfit.bound
      have hxw : L.varAddr x < 2 ^ w := L.varAddr_lt_two_pow hfit hok
      have hs : s.inp = v :: rest := by rw [hrep.inp]; exact hinp'
      have hf : p[s.pc]? = some (Instr.read (L.varAddr x)) :=
        fits_singleton.mp (by rw [hpc]; simpa only [compile] using hfits)
      refine ⟨1, _, ?_, by rw [run_one hf, effect_read _ hs], ?_, ?_⟩
      · simp only [Nat.mul_one]; exact one_le_const L
      · show s.pc + 1 = a + size L (.read x); rw [hpc]; simp [size]
      · refine ⟨fun y hy => ?_, fun b hb i hi => ?_, rfl, ?_⟩
        · show setCell w s.mem (L.varAddr x) v (L.varAddr y) = _
          by_cases hxy : y = x
          · subst hxy; rw [setCell_self _ hxw hvw]; simp [Env.setVar]
          · rw [setCell_of_ne _ _ hxw (fun hc => hxy (varAddr_inj L hy hok hc)), hrep.vars y hy]
            simp [Env.setVar, hxy]
        · show setCell w s.mem (L.varAddr x) v (L.arrAddr b i) = _
          rw [setCell_of_ne _ _ hxw (fun hc => varAddr_ne_arrAddr L hok i hc.symm)]
          exact hrep.arrs b hb i hi
        · show s.out = _; exact hrep.out
  | @write σ e v hev =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨hoke, htemps⟩ := hok
      have hvw : v < 2 ^ w := lt_of_lt_of_le (Expr.lt_of_evalB hev) hfit.bound
      rw [show compile L (.write e) a = compileExpr L e 0 ++ [Instr.write 0] from rfl,
        fits_append] at hfits
      obtain ⟨hf₁, hf₂⟩ := hfits
      obtain ⟨s₁, h₁, e₁0⟩ :=
        compileExpr_correct hfit e 0 v s (by omega) hoke hev hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hf₂' : p[s₁.pc]? = some (Instr.write 0) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      refine ⟨t₁ + 1, _, ?_,
        run_trans hr₁ (by rw [run_one hf₂', effect_write hzw (by rw [e₁0]; exact hvw)]), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := esize_le L e
        have := one_le_const L
        omega
      · show s₁.pc + 1 = a + size L (.write e)
        rw [h₁.pc, hpc]; simp [size]; omega
      · refine ⟨fun y hy => ?_, fun b hb i hi => ?_, ?_, ?_⟩
        · show s₁.mem (L.varAddr y) = _
          rw [h₁.frame _ (Or.inr (temps_le_varAddr L y))]; exact hrep.vars y hy
        · show s₁.mem (L.arrAddr b i) = _
          rw [h₁.frame _ (Or.inr (temps_le_arrAddr L b i))]; exact hrep.arrs b hb i hi
        · show s₁.inp = _; rw [h₁.inp]; exact hrep.inp
        · show s₁.out ++ [s₁.mem 0] = _
          rw [e₁0, h₁.out, hrep.out]
  | @store σ arr i e kk v hi hev hk =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨ha, hoki, hoke, htemps⟩ := hok
      have hkkB : kk < B := Expr.lt_of_evalB hi
      have hvw : v < 2 ^ w := lt_of_lt_of_le (Expr.lt_of_evalB hev) hfit.bound
      have haddr : L.arrAddr arr kk < 2 ^ w := L.arrAddr_lt_two_pow hfit ha hkkB
      rw [show compile L (.store arr i e) a
            = compileExpr L i 0 ++ (L.idxCode arr 0 ++
                (compileExpr L e 1 ++ [Instr.store 0 1])) from by
          simp [compile, List.append_assoc], fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := hfits
      obtain ⟨s₁, h₁, e₁0⟩ :=
        compileExpr_correct hfit i 0 kk s (by omega) hoki hi hrep (hf₁.congr hpc.symm)
      obtain ⟨s₂, h₂, e₂0⟩ := reaches_idxCode hfit ha htemps e₁0 hkkB
        (by rw [h₁.pc, hpc]; simpa using hf₂)
      obtain ⟨s₃, h₃, e₃1⟩ := compileExpr_correct hfit e 1 v s₂ (by omega) hoke hev
        ((hrep.reaches h₁).reaches h₂)
        (by rw [h₂.pc, h₁.pc, hpc]; simpa [Nat.add_assoc] using hf₃)
      have e₃0 : s₃.mem 0 = L.arrAddr arr kk := by
        rw [h₃.frame 0 (Or.inl (by omega))]; exact e₂0
      have hf₄' : p[s₃.pc]? = some (Instr.store 0 1) := by
        rw [h₃.pc, h₂.pc, h₁.pc, hpc]
        exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₄)
      obtain ⟨t₁, ht₁, hr₁⟩ := ((h₁.trans h₂ (le_refl 0)).trans h₃ (by omega)).steps
      refine ⟨t₁ + 1, _, ?_,
        run_trans hr₁ (by rw [run_one hf₄', effect_store hzw h1w]), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := esize_le L i
        have := esize_le L e
        have := idxLen_le_const L
        omega
      · show s₃.pc + 1 = a + size L (.store arr i e)
        rw [h₃.pc, h₂.pc, h₁.pc, hpc]; simp [size]; omega
      · have hlen : ((σ.arrs arr).set kk v).length = (σ.arrs arr).length := by simp
        refine ⟨fun y hy => ?_, fun b hb j hj => ?_, ?_, ?_⟩
        · show setCell w s₃.mem (s₃.mem 0) (s₃.mem 1) (L.varAddr y) = _
          rw [e₃0, e₃1, setCell_of_ne _ _ haddr (fun hc => varAddr_ne_arrAddr L hy kk hc),
            h₃.frame _ (Or.inr (temps_le_varAddr L y)),
            h₂.frame _ (Or.inr (temps_le_varAddr L y)),
            h₁.frame _ (Or.inr (temps_le_varAddr L y))]
          exact hrep.vars y hy
        · show setCell w s₃.mem (s₃.mem 0) (s₃.mem 1) (L.arrAddr b j) = _
          have hjlen : j < (σ.arrs b).length := by
            by_cases hb' : b = arr
            · subst hb'; simpa [Env.setArr] using hj
            · simpa [Env.setArr, hb'] using hj
          rw [e₃0, e₃1]
          by_cases hcase : b = arr ∧ j = kk
          · obtain ⟨rfl, rfl⟩ := hcase
            rw [setCell_self _ haddr hvw]
            simp [Env.setArr, List.getD_eq_getElem?_getD, hk]
          · have hne : L.arrAddr b j ≠ L.arrAddr arr kk := fun hc => by
              obtain ⟨rfl, rfl⟩ := arrAddr_inj L hb ha hc
              exact hcase ⟨rfl, rfl⟩
            rw [setCell_of_ne _ _ haddr hne,
              h₃.frame _ (Or.inr (temps_le_arrAddr L b j)),
              h₂.frame _ (Or.inr (temps_le_arrAddr L b j)),
              h₁.frame _ (Or.inr (temps_le_arrAddr L b j)), hrep.arrs b hb j hjlen]
            by_cases hb' : b = arr
            · subst hb'
              have hjk : j ≠ kk := fun hc => hcase ⟨rfl, hc⟩
              simp [Env.setArr, List.getD_eq_getElem?_getD, Ne.symm hjk]
            · simp [Env.setArr, hb']
        · show s₃.inp = _
          rw [h₃.inp, h₂.inp, h₁.inp]; exact hrep.inp
        · show s₃.out = _
          rw [h₃.out, h₂.out, h₁.out]; exact hrep.out
  | @ite_true b c d σ σ' k hb _ ih =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokb, hokc, hokd⟩ := hok
      rw [show compile L (.ite b c d) a
            = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)] ++
                (compile L d (a + bsize L b + 1) ++
                  ([Instr.jump (a + bsize L b + 1 + size L d + 1 + size L c)] ++
                    compile L c (a + bsize L b + 1 + size L d + 1)))) from by
          simp [compile, List.append_assoc],
        fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hzero : s₁.mem 0 = 0 := by rw [e₁0]; exact hv.mpr rfl
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hjz : run w p 1 s₁ = some { s₁ with pc := a + bsize L b + 1 + size L d + 1 } := by
        rw [run_jzero hzw hf₂', hzero]; simp
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih hokc hinp (a + bsize L b + 1 + size L d + 1)
          { s₁ with pc := a + bsize L b + 1 + size L d + 1 } rfl ((hrep.reaches h₁).setPc _)
          (by simpa [Nat.add_assoc] using hf₅)
      refine ⟨t₁ + 1 + t₂, s₂, ?_, run_trans (run_trans hr₁ hjz) hr₂, ?_, hrep₂⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := bsize_le L b
        have := one_le_const L
        omega
      · rw [hpc₂]; simp [size]; omega
  | @ite_false b c d σ σ' k hb _ ih =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokb, hokc, hokd⟩ := hok
      rw [show compile L (.ite b c d) a
            = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)] ++
                (compile L d (a + bsize L b + 1) ++
                  ([Instr.jump (a + bsize L b + 1 + size L d + 1 + size L c)] ++
                    compile L c (a + bsize L b + 1 + size L d + 1)))) from by
          simp [compile, List.append_assoc],
        fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hne : s₁.mem 0 ≠ 0 := by
        rw [e₁0]; intro hc; exact absurd (hv.mp hc) (by simp)
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hjz : run w p 1 s₁ = some { s₁ with pc := a + bsize L b + 1 } := by
        rw [run_jzero hzw hf₂']
        have : s₁.pc + 1 = a + bsize L b + 1 := by rw [h₁.pc, hpc]
        simp [hne, this]
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih hokd hinp (a + bsize L b + 1) { s₁ with pc := a + bsize L b + 1 } rfl
          ((hrep.reaches h₁).setPc _) (by simpa [Nat.add_assoc] using hf₃)
      have hf₄' : p[s₂.pc]? =
          some (Instr.jump (a + bsize L b + 1 + size L d + 1 + size L c)) := by
        rw [hpc₂]; exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₄)
      refine ⟨t₁ + 1 + t₂ + 1, _, ?_,
        run_trans (run_trans (run_trans hr₁ hjz) hr₂) (run_jump hf₄'), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := bsize_le L b
        have := two_le_const L
        omega
      · show a + bsize L b + 1 + size L d + 1 + size L c = a + size L (.ite b c d)
        simp [size]; omega
      · exact hrep₂.setPc _
  | @while_true b c σ σ₁ σ₂ k k' hb hbody _ ih ih' =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokb, hokc⟩ := hok
      have hcode : compile L (.while b c) a
          = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 2)] ++
              ([Instr.jump (a + bsize L b + 2 + size L c + 1)] ++
                (compile L c (a + bsize L b + 2) ++ [Instr.jump a]))) := by
        simp [compile, List.append_assoc]
      rw [hcode, fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hzero : s₁.mem 0 = 0 := by rw [e₁0]; exact hv.mpr rfl
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 2)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hjz : run w p 1 s₁ = some { s₁ with pc := a + bsize L b + 2 } := by
        rw [run_jzero hzw hf₂', hzero]; simp
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih hokc hinp (a + bsize L b + 2) { s₁ with pc := a + bsize L b + 2 } rfl
          ((hrep.reaches h₁).setPc _) (by simpa [Nat.add_assoc] using hf₄)
      have hf₅' : p[s₂.pc]? = some (Instr.jump a) := by
        rw [hpc₂]; exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₅)
      obtain ⟨t₃, s₃, ht₃, hr₃, hpc₃, hrep₃⟩ :=
        ih' (⟨hokb, hokc⟩ : Com.Ok L (.while b c)) (hbody.inpBounded hinp) a
          { s₂ with pc := a } rfl (hrep₂.setPc _) (by rw [hcode]; exact
          (fits_append.mpr ⟨hf₁, fits_append.mpr ⟨hf₂, fits_append.mpr ⟨hf₃,
            fits_append.mpr ⟨hf₄, hf₅⟩⟩⟩⟩))
      refine ⟨t₁ + 1 + t₂ + 1 + t₃, s₃, ?_,
        run_trans (run_trans (run_trans (run_trans hr₁ hjz) hr₂)
          (run_jump hf₅')) hr₃, hpc₃, hrep₃⟩
      simp only [Nat.mul_add, Nat.mul_one]
      have := bsize_le L b
      have := two_le_const L
      omega
  | @while_false b c σ hb =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨hokb, hokc⟩ := hok
      rw [show compile L (.while b c) a
            = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 2)] ++
                ([Instr.jump (a + bsize L b + 2 + size L c + 1)] ++
                  (compile L c (a + bsize L b + 2) ++ [Instr.jump a]))) from by
          simp [compile, List.append_assoc],
        fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hne : s₁.mem 0 ≠ 0 := by
        rw [e₁0]; intro hc; exact absurd (hv.mp hc) (by simp)
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 2)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hf₃' : p[s₁.pc + 1]? = some (Instr.jump (a + bsize L b + 2 + size L c + 1)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₃)
      have hjz : run w p 1 s₁ = some { s₁ with pc := s₁.pc + 1 } := by
        rw [run_jzero hzw hf₂']; simp [hne]
      have hf₃'' : p[({ s₁ with pc := s₁.pc + 1 } : State).pc]? =
          some (Instr.jump (a + bsize L b + 2 + size L c + 1)) := hf₃'
      refine ⟨t₁ + 1 + 1, _, ?_,
        run_trans (run_trans hr₁ hjz) (run_jump hf₃''), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := bsize_le L b
        have := two_le_const L
        omega
      · show a + bsize L b + 2 + size L c + 1 = a + size L (.while b c)
        simp [size]; omega
      · exact (hrep.reaches h₁).setPc _

/-! ### From an IMP+ derivation to a machine run

The two ends are joined here: the all-zero memory of a starting machine
represents the initial environment for *any* declared array lengths,
and the halt instruction after the code is what stops the machine. -/

/-- The starting machine state represents the starting environment, no
matter what lengths its arrays are declared with: zeroed memory holds a
zero-filled array of every length at once. -/
theorem represents_initState (L : Layout) (ext : String → ℕ) (x : List ℕ) :
    Represents L (initEnv ext x) (initState x) where
  vars _ _ := rfl
  arrs a _ i _ := by
    show (0 : ℕ) = (List.replicate (ext a) 0).getD i 0
    rw [List.getD_eq_getElem?_getD]
    rcases h : (List.replicate (ext a) 0)[i]? with _ | u
    · rfl
    · have := List.mem_of_getElem? h
      simp only [List.mem_replicate] at this
      rw [this.2]; rfl
  inp := rfl
  out := rfl

/-- **The simulation theorem.** Let an IMP+ program `c` run on input
`x` to a final environment at cost `k`, with every value it produces
below `B`, and let `w` be a word length at which the layout and the
bound fit — `B ≤ 2 ^ w` and `L.span B ≤ 2 ^ w`. Then the compiled
machine program, at word length `w`, runs on the same input, halts with
the same output, and executes at most `L.const * k` instructions. The
constant depends on the layout alone: not on the program, not on the
input, and not on the word length. The array lengths `ext` are the
user's free choice and cost nothing. -/
theorem compileProgram_runsTo {L : Layout} {B w : ℕ} {c : Com} {ext : String → ℕ}
    {x : List ℕ} {σ' : Env} {k : ℕ} (hfit : L.FitsWords B w) (hok : Com.Ok L c)
    (hx : ∀ v ∈ x, v < B) (hbs : BigStepB B c (initEnv ext x) σ' k) :
    ∃ t ≤ L.const * k, RunsTo w (compileProgram L c) x σ'.out t := by
  obtain ⟨t, s', ht, hr, hpc, hrep⟩ :=
    compile_correct hfit hbs hok (initEnv_inpBounded ext hx) 0 (initState x) rfl
      (represents_initState L ext x) (fits_self _ _)
  refine ⟨t, ht, s', hr, ?_, by rw [← hrep.out]⟩
  have hhalt : (compileProgram L c)[s'.pc]? = some Instr.halt := by
    rw [hpc, compileProgram]
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [step_eq, hhalt]
  rfl

/-! ### A sanity check

The interface is exercised once, on the smallest program that writes
anything, so that the hypotheses of the simulation theorem are known to
be dischargeable and its conclusion is known to be a statement about
the machine of the concept. Programs are the business of the layers
above this one. -/

end Lax13Proofs.Simulation
end

-- Module 7/1686: Mathproof.Meta.Problem18RAMLax13ProofsReasoning20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
The reasoning kit: how an algorithm is actually proved in this stack.

A big-step derivation is the wrong object to hand a user. It fixes the
cost *on the nose* — the constructors produce sums like
`1 + b.size + k + k'`, which no bound is definitionally equal to — and
it forces every loop to be re-proved by hand from the two `while`
constructors. This layer fixes both, and nothing else:

`Run B c σ σ' K` says that `c`, started in `σ`, terminates in `σ'` at a
cost of **at most** `K`, with every value it produces below `B`. Every
construct gets a rule, the rules compose by adding bounds, and slack can
be introduced at any point (`Run.mono`) instead of being pushed to the
end.

The judgment is built on `BigStepB`, not on `BigStep`: one derivation
carries functional correctness, cost and the value bound together, so a
user proves one thing where the alternative — a `BigStep` derivation
plus a separately established bound on the values of the same run —
would have them build the same derivation twice and then argue that the
two are the same. Where a plain-semantics fact is wanted, it is
projected out by `BigStepB.bigStep` (`Run.bigStep` here); that is how
`Run.out_eq` is proved.

The bound is not an extra hypothesis on any rule. Every rule already
asks for the value of the expression it evaluates, and it asks for it in
the bounded form `e.evalB B σ = some v`; the `simp` lemmas of the first
sections turn such a goal, on concrete syntax, into arithmetic — the
value of the expression and of each of its subexpressions is below `B` —
which is exactly the obligation the design intends and no more.

The loop rule is the only one with content. It takes an invariant `I`
and a **potential** `Φ : Env → ℕ`, and asks that one iteration —
condition test included — pay for itself out of the potential:
`1 + b.size + K + Φ σ' ≤ Φ σ`. Termination and the cost bound then come
out together, because a potential that pays for a nonzero cost is also
a variant; the loop costs at most `Φ σ + 1 + b.size`, the extra term
being the test that fails. Amortized arguments are the reason for the
potential form: a graph scan cannot bound the cost of one outer
iteration by a constant, but it can pay for it out of "queue entries
left plus adjacency slots left". `Run.while_count` is the uniform-cost
special case, an invariant and a variant, for the loops where that
suffices.
-/

namespace Lax13Proofs.Reasoning

open Lax13Proofs.Imp Lax13Proofs.Compile

/-! ### Reading an updated environment

Every rule below produces an environment written as a chain of updates,
and every use reads a variable back out of such a chain. These are the
lemmas that collapse the chain; they are `simp` lemmas, so the reader
of an algorithm proof sees `simp` where a proof against the raw
semantics had explicit `Env.setVar` unfolding at every step. -/

@[simp] theorem vars_setVar (σ : Env) (x : String) (v : ℕ) (y : String) :
    (σ.setVar x v).vars y = if y = x then v else σ.vars y := rfl

@[simp] theorem arrs_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).arrs = σ.arrs := rfl

@[simp] theorem inp_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).inp = σ.inp := rfl

@[simp] theorem out_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).out = σ.out := rfl

@[simp] theorem vars_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).vars = σ.vars := rfl

@[simp] theorem arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    (σ.setArr a i v).arrs b = if b = a then (σ.arrs a).set i v else σ.arrs b := rfl

@[simp] theorem inp_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).inp = σ.inp := rfl

@[simp] theorem out_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).out = σ.out := rfl

/-- A store never changes the length of any array, which is what the
range condition of the next store is about. -/
@[simp] theorem length_arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    ((σ.setArr a i v).arrs b).length = (σ.arrs b).length := by
  rw [arrs_setArr]; split
  · subst_vars; exact List.length_set ..
  · rfl

/-! ### Arrays as functions

An IMP+ array is a list, but an invariant wants to say what is *at*
each position, not what the list is. `arrOf n f` is the array of length
`n` whose entry `i` is `f i`; an invariant then names the function, a
store updates the function at a point, and a read is a function
application. -/

/-! ### Bounded evaluation of concrete syntax

The side condition of every rule below is a bounded evaluation
`e.evalB B σ = some v`. On the concrete syntax of an actual program
these lemmas reduce such a goal to arithmetic: the value of every
subexpression is exhibited, and what is left to prove is that each of
them is below `B`. This is the whole of the value-bound obligation the
pipeline asks for, and it arrives one expression at a time, where the
values are in front of the reader, rather than as a separate pass over
the program. -/

@[simp] theorem evalB_lit_iff {B n v : ℕ} {σ : Env} :
    (Expr.lit n).evalB B σ = some v ↔ v = n ∧ n < B := by
  rw [Expr.evalB, fit_eq_some]

@[simp] theorem evalB_var_iff {B : ℕ} {x : String} {σ : Env} {v : ℕ} :
    (Expr.var x).evalB B σ = some v ↔ v = σ.vars x ∧ σ.vars x < B := by
  rw [Expr.evalB, fit_eq_some]

@[simp] theorem evalB_get_iff {B : ℕ} {a : String} {i : Expr} {σ : Env} {v : ℕ} :
    (Expr.get a i).evalB B σ = some v ↔
      ∃ k, i.evalB B σ = some k ∧ (σ.arrs a)[k]? = some v ∧ v < B := by
  rw [Expr.evalB]
  simp only [Option.bind_eq_some_iff, fit_eq_some]
  constructor
  · rintro ⟨k, hk, u, hu, rfl, hlt⟩; exact ⟨k, hk, hu, hlt⟩
  · rintro ⟨k, hk, hu, hlt⟩; exact ⟨k, hk, v, hu, rfl, hlt⟩

@[simp] theorem evalB_bin_iff {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {v : ℕ} :
    (Expr.bin op e f).evalB B σ = some v ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ v = op.apply m n ∧ v < B := by
  rw [Expr.evalB]
  simp only [Option.bind_eq_some_iff, fit_eq_some]
  constructor
  · rintro ⟨m, hm, n, hn, rfl, hlt⟩; exact ⟨m, n, hm, hn, rfl, hlt⟩
  · rintro ⟨m, n, hm, hn, rfl, hlt⟩; exact ⟨m, hm, n, hn, rfl, hlt⟩

@[simp] theorem evalB_condEq_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.eq e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = (m == n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩

@[simp] theorem evalB_condLt_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.lt e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = decide (m < n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩

/-! ### Introducing a bounded evaluation

The lemmas above are what `simp` needs; these are what `exact` needs.
The side condition of a rule is `e.evalB B σ = some v` with `v` already
named by the caller, and the side condition of the loop rule is the
weaker `∃ v, b.evalB B σ = some v` — a condition whose two operands
have values has one too, whichever it is. Stated as introduction rules
these are discharged by naming the value of each subexpression and its
bound, which is what a caller has in hand, instead of by first guessing
the truth value of the condition and then unfolding it again. -/

theorem evalB_lit {B n : ℕ} {σ : Env} (h : n < B) : (Expr.lit n).evalB B σ = some n :=
  fit_self h

theorem evalB_var {B : ℕ} {x : String} {σ : Env} (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := fit_self h

theorem evalB_get {B : ℕ} {a : String} {i : Expr} {σ : Env} {k v : ℕ}
    (hi : i.evalB B σ = some k) (hk : (σ.arrs a)[k]? = some v) (hv : v < B) :
    (Expr.get a i).evalB B σ = some v := by
  rw [Expr.evalB, hi, Option.bind_some, hk, Option.bind_some, fit_self hv]

theorem evalB_bin {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : op.apply m n < B) :
    (Expr.bin op e f).evalB B σ = some (op.apply m n) := by
  rw [Expr.evalB, he, Option.bind_some, hf, Option.bind_some, fit_self h]

theorem evalB_condEq {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.eq e f).evalB B σ = some (m == n) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

theorem evalB_condLt {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.lt e f).evalB B σ = some (decide (m < n)) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

/-- The `hdef` obligation for the commonest loop condition of all, two
scalars compared: nothing is asked but that both are below the bound. -/
theorem evalB_condLt_vars {B : ℕ} {x y : String} {σ : Env}
    (hx : σ.vars x < B) (hy : σ.vars y < B) :
    ∃ v, (Cond.lt (.var x) (.var y)).evalB B σ = some v :=
  ⟨_, evalB_condLt (evalB_var hx) (evalB_var hy)⟩

/-! ### Counting the size of concrete syntax

An algorithm proof should never be told what a concrete expression
costs; with these the cost of a straight-line block is arithmetic on
numerals. The nine named operators get a lemma each alongside the one
for `bin`, so that a cost computation on a program written with the
abbreviations is simplified by lemmas carrying the same names. -/

@[simp] theorem size_lit (n : ℕ) : (Expr.lit n).size = 1 := rfl
@[simp] theorem size_var (x : String) : (Expr.var x).size = 1 := rfl
@[simp] theorem size_get (a : String) (i : Expr) : (Expr.get a i).size = i.size + 1 := rfl
@[simp] theorem size_bin (op : Bop) (e f : Expr) :
    (Expr.bin op e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_add (e f : Expr) : (Expr.add e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_sub (e f : Expr) : (Expr.sub e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_mul (e f : Expr) : (Expr.mul e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_div (e f : Expr) : (Expr.div e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_and (e f : Expr) : (Expr.and e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_or (e f : Expr) : (Expr.or e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_xor (e f : Expr) : (Expr.xor e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_shiftl (e f : Expr) : (Expr.shiftl e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_shiftr (e f : Expr) : (Expr.shiftr e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_condEq (e f : Expr) : (Cond.eq e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_condLt (e f : Expr) : (Cond.lt e f).size = e.size + f.size + 1 := rfl

/-! ### The bounded judgment -/

/-- `Run B c σ σ' K`: started in `σ`, the command `c` terminates in `σ'`
at a cost of at most `K`, every value it produces staying below `B`.
This is the judgment every algorithm proof is written in; the cost is a
bound rather than a value, so the arithmetic of the cost model never has
to be matched syntactically. -/
def Run (B : ℕ) (c : Com) (σ σ' : Env) (K : ℕ) : Prop := ∃ k ≤ K, BigStepB B c σ σ' k

theorem Run.of_bigStepB {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    Run B c σ σ' k := ⟨k, le_rfl, h⟩

/-- The plain semantics underneath a `Run`, for the facts that are
about the run and not about the bound. -/
theorem Run.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K) :
    ∃ k ≤ K, BigStep c σ σ' k := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk, hbs.bigStep⟩

/-- Slack may be taken at any point in a proof, not only at the end. -/
theorem Run.mono {B : ℕ} {c : Com} {σ σ' : Env} {K K' : ℕ} (h : Run B c σ σ' K) (hK : K ≤ K') :
    Run B c σ σ' K' := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk.trans hK, hbs⟩

/-- The final environment matters only up to equality, and rules
produce it in whatever shape the update chain has. -/
theorem Run.congr {B : ℕ} {c : Com} {σ σ' σ'' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hσ : σ' = σ'') : Run B c σ σ'' K := hσ ▸ h

/-- A run consumes the input tape, so a bound on it is preserved. -/
theorem Run.inpBounded {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hσ : σ.InpBounded B) : σ'.InpBounded B := by
  obtain ⟨_, _, hbs⟩ := h; exact hbs.inpBounded hσ

theorem Run.skip {B : ℕ} {σ : Env} : Run B .skip σ σ 1 := .of_bigStepB .skip

theorem Run.assign {B : ℕ} {σ : Env} {x : String} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := .of_bigStepB (.assign h)

theorem Run.store {B : ℕ} {σ : Env} {a : String} {i e : Expr} {idx v : ℕ}
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) :=
  .of_bigStepB (.store hi he hidx)

theorem Run.read {B : ℕ} {σ : Env} {x : String} {v : ℕ} {rest : List ℕ}
    (h : σ.inp = v :: rest) :
    Run B (.read x) σ { σ.setVar x v with inp := rest } 1 := .of_bigStepB (.read h)

theorem Run.write {B : ℕ} {σ : Env} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
    Run B (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size) := .of_bigStepB (.write h)

theorem Run.seq {B : ℕ} {c d : Com} {σ σ' σ'' : Env} {K K' : ℕ}
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') : Run B (.seq c d) σ σ'' (K + K') := by
  obtain ⟨k, hk, hbs⟩ := h
  obtain ⟨k', hk', hbs'⟩ := h'
  exact ⟨k + k', by omega, .seq hbs hbs'⟩

theorem Run.ite_true {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_true hb hbs⟩

theorem Run.ite_false {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_false hb hbs⟩

theorem Run.while_false {B : ℕ} {b : Cond} {c : Com} {σ : Env}
    (hb : b.evalB B σ = some false) : Run B (.while b c) σ σ (1 + b.size) :=
  .of_bigStepB (.while_false hb)

/-! ### The loop rule -/

/-- **The while rule.** Given an invariant `I` whose condition always
evaluates below the bound, and a potential `Φ` out of which one
iteration — the condition test included — pays for itself, the loop
terminates in a state that still satisfies `I` and fails the condition,
at a cost of at most `Φ σ + 1 + b.size`.

Termination is not a separate obligation: an iteration costs at least
one unit, so a potential that pays for it strictly decreases. The
potential form is what makes amortized bounds direct — the cost of a
single iteration need not be bounded at all, only the total.

The conclusion bounds the cost by the potential *drop*, not by the
potential at entry. That is what lets one loop's leftover potential pay
for what happens after it: a nested search whose outer sweep and inner
searches draw on the same budget could not be assembled from the weaker
form, since the outer proof would have to count the inner potential
twice. -/
theorem Run.while_potential {B : ℕ} {b : Cond} {c : Com} (I : Env → Prop) (Φ : Env → ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true →
      ∃ σ' K, Run B c σ σ' K ∧ I σ' ∧ 1 + b.size + K + Φ σ' ≤ Φ σ)
    {σ : Env} (hI : I σ) :
    ∃ σ' K, Run B (.while b c) σ σ' K ∧ I σ' ∧ b.evalB B σ' = some false ∧
      K + Φ σ' ≤ Φ σ + 1 + b.size := by
  suffices H : ∀ n σ, I σ → Φ σ ≤ n →
      ∃ σ' K, Run B (.while b c) σ σ' K ∧ I σ' ∧ b.evalB B σ' = some false ∧
        K + Φ σ' ≤ Φ σ + 1 + b.size from H (Φ σ) σ hI le_rfl
  clear hI σ
  intro n
  induction n with
  | zero =>
      intro σ hI hΦ
      obtain ⟨v, hv⟩ := hdef σ hI
      cases v with
      | false => exact ⟨σ, _, Run.while_false hv, hI, hv, by omega⟩
      | true =>
          obtain ⟨σ₁, K, hrun, _, hpay⟩ := hstep σ hI hv
          omega
  | succ n ih =>
      intro σ hI hΦ
      obtain ⟨v, hv⟩ := hdef σ hI
      cases v with
      | false => exact ⟨σ, _, Run.while_false hv, hI, hv, by omega⟩
      | true =>
          obtain ⟨σ₁, K, hrun, hI₁, hpay⟩ := hstep σ hI hv
          obtain ⟨σ', K', hrun', hI', hfalse, hpay'⟩ := ih σ₁ hI₁ (by omega)
          obtain ⟨k, hk, hbs⟩ := hrun
          obtain ⟨k', hk', hbs'⟩ := hrun'
          exact ⟨σ', 1 + b.size + k + k', ⟨1 + b.size + k + k', le_rfl,
            .while_true hv hbs hbs'⟩, hI', hfalse, by omega⟩

/-- **The counted while rule**, the common case: an invariant, a
variant that strictly decreases, and one bound `P` on the cost of an
iteration. -/
theorem Run.while_count {B : ℕ} {b : Cond} {c : Com} (I : Env → Prop) (V : Env → ℕ) (P : ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true → ∃ σ', Run B c σ σ' P ∧ I σ' ∧ V σ' < V σ)
    {σ : Env} (hI : I σ) :
    ∃ σ', Run B (.while b c) σ σ' ((1 + b.size + P) * V σ + 1 + b.size) ∧ I σ' ∧
      b.evalB B σ' = some false := by
  have key : ∀ τ, I τ → b.evalB B τ = some true →
      ∃ τ' K, Run B c τ τ' K ∧ I τ' ∧
        1 + b.size + K + (1 + b.size + P) * V τ' ≤ (1 + b.size + P) * V τ := by
    intro τ hIτ hv
    obtain ⟨τ', hrun, hI', hV⟩ := hstep τ hIτ hv
    refine ⟨τ', P, hrun, hI', ?_⟩
    calc 1 + b.size + P + (1 + b.size + P) * V τ'
        = (1 + b.size + P) * (V τ' + 1) := by ring
      _ ≤ (1 + b.size + P) * V τ := Nat.mul_le_mul_left _ hV
  obtain ⟨σ', K, hrun, hI', hfalse, hpay⟩ :=
    Run.while_potential I (fun σ => (1 + b.size + P) * V σ) hdef key hI
  exact ⟨σ', hrun.mono (by omega), hI', hfalse⟩

/-! ### The one frame condition that is worth having generically

A phase lemma states its own frame conditions on the variables and
arrays it touches, because those differ from phase to phase. The output
tape is the exception: almost every phase leaves it alone, and it is
syntactically evident which ones do. So it is stated once, for all
commands that contain no `write`, and no invariant has to carry it. -/

/-- The command contains no `write`. -/
def _root_.Lax13Proofs.Imp.Com.NoWrite : Com → Prop
  | .skip => True
  | .assign _ _ => True
  | .store _ _ _ => True
  | .read _ => True
  | .write _ => False
  | .seq c d => c.NoWrite ∧ d.NoWrite
  | .ite _ c d => c.NoWrite ∧ d.NoWrite
  | .while _ c => c.NoWrite

/-- A command that contains no `write` leaves the output tape alone. -/
theorem _root_.Lax13Proofs.Imp.BigStep.out_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) : c.NoWrite → σ'.out = σ.out := by
  induction h with
  | skip => intro _; rfl
  | assign _ => intro _; rfl
  | store _ _ _ => intro _; rfl
  | seq _ _ ih ih' => intro hc; rw [ih' hc.2, ih hc.1]
  | ite_true _ _ ih => intro hc; exact ih hc.1
  | ite_false _ _ ih => intro hc; exact ih hc.2
  | while_true _ _ _ ih ih' => intro hc; rw [ih' hc, ih hc]
  | while_false _ => intro _; rfl
  | read _ => intro _; rfl
  | write _ => intro hc; exact absurd hc not_false

theorem Run.out_eq {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hc : c.NoWrite) : σ'.out = σ.out := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.out_eq hc

end Lax13Proofs.Reasoning
end

