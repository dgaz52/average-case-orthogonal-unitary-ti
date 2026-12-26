/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.P001

@[expose] public section
set_option linter.all false

-- Module 257/1686: Mathproof.Meta.Problem18RAMLax51BinaryWordEncoding20261001
-- Third-party (see NOTICE B6): Adapted from Lax archive submission 51, RAM-TM (https://github.com/szymtor/RAM-TM@6fe5a3d94f6c2da46cc2c5ab98cd36997b130737), by Szymon Toruńczyk and Codex 5.6, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
---
title: Binary encoding of finite words
type: definition
---
A finite list of natural numbers is encoded over a three-symbol alphabet.
Each number begins with a separator and is followed by its canonical
least-significant-bit-first binary expansion. Thus zero is represented by a
separator with no following bits, and the next separator begins the next
number. The empty list is represented by the empty string.

This encoding is self-delimiting at the level of numbers: separators cannot
occur as binary digits. Its length is the common input-size measure used by
the Turing-machine and word-RAM polynomial-time definitions in this
submission.
-/

set_option autoImplicit false

namespace Lax51.BinaryWordEncoding

/-- The finite alphabet used to encode lists of natural numbers. -/
inductive Symbol
  | separator
  | zero
  | one
  deriving DecidableEq, Fintype, Inhabited

/-- Encode one natural number, including the separator which begins it. -/
def encodeNat (n : ℕ) : List Symbol :=
  .separator :: n.bits.map (fun b => if b then .one else .zero)

/-- The canonical binary encoding of a finite list of natural numbers. -/
def encode (x : List ℕ) : List Symbol :=
  x.flatMap encodeNat

/-- The bit-size of a finite list of natural numbers. -/
def bitSize (x : List ℕ) : ℕ :=
  (encode x).length

end Lax51.BinaryWordEncoding
end

-- Module 258/1686: Mathproof.Meta.Problem18RAMLax51RamPolytime20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
---
title: Polynomial-time computation by a word RAM
type: definition
---
A total function from finite lists of natural numbers to finite lists of
natural numbers is computable in polynomial time by a word RAM when there
are one uniform program, a polynomial word-length bound, and a polynomial
running-time bound with the following property.

For an input whose canonical binary encoding has length *n*, the RAM receives
the physical tape `x.length :: x`. Every tape and output entry fits in a word
of the bounded length, and at every word length at least that bound the program
returns the exact output within the bounded number of RAM instructions. Both
polynomials are evaluated at *n*.

Measuring input size in bits, rather than in the number of entries, puts the
RAM and Turing machine on the same input-size scale. Requiring correctness
at every sufficiently large word length makes the program uniform in the
word length. Requiring a polynomial sufficient word length is what permits
a Turing machine to simulate each operation on a word in polynomial time.
No lower bound such as logarithmic word length is separately necessary:
the explicit fitting condition says directly that the length prefix, all
native input entries, and all exact output entries are representable.
-/

set_option autoImplicit false

namespace Lax51.RamPolytime

open Lax13.Ram
open Lax51.BinaryWordEncoding

/-- Every entry of `x` is representable by a word of `w` bits. -/
def FitsInWords (w : ℕ) (x : List ℕ) : Prop :=
  ∀ a ∈ x, a < 2 ^ w

/-- Polynomial-time computation by one uniform word-RAM program, measured
in the bit-size of the logical word-list input.  The physical input tape is
length-prefixed, so a program can consume exactly the logical input and then
continue computing even though the underlying RAM's exhausted-input behavior
is an unconditional halt. -/
def RamPolytime (f : List ℕ → List ℕ) : Prop :=
  ∃ (p : Program) (wordBound timeBound : Polynomial ℕ),
    ∀ x : List ℕ,
      FitsInWords (wordBound.eval (bitSize x)) ((x.length :: x) ++ f x) ∧
        ∀ w : ℕ, wordBound.eval (bitSize x) ≤ w →
          ∃ t ≤ timeBound.eval (bitSize x),
            RunsTo w p (x.length :: x) (f x) t

end Lax51.RamPolytime
end

-- Module 259/1686: Mathproof.Meta.Problem18RAMLax51ProofsEncoding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.Encoding

open Lax51.BinaryWordEncoding

@[simp] theorem encode_nil : encode [] = [] := rfl

@[simp] theorem encode_cons (a : ℕ) (x : List ℕ) :
    encode (a :: x) = encodeNat a ++ encode x := rfl

@[simp] theorem bitSize_nil : bitSize [] = 0 := rfl

theorem bitSize_cons (a : ℕ) (x : List ℕ) :
    bitSize (a :: x) = (Nat.bits a).length + 1 + bitSize x := by
  simp [bitSize, encode, encodeNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem length_le_bitSize (x : List ℕ) : x.length ≤ bitSize x := by
  induction x with
  | nil => simp
  | cons a x ih =>
      rw [bitSize_cons]
      simp only [List.length_cons]
      omega

theorem bits_length_add_one_le_bitSize_of_mem {a : ℕ} {x : List ℕ}
    (ha : a ∈ x) : a.bits.length + 1 ≤ bitSize x := by
  induction x with
  | nil => simp at ha
  | cons b x ih =>
      rw [bitSize_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have := ih ha
        omega

theorem mem_lt_two_pow_bitSize_add_one {a : ℕ} {x : List ℕ} (ha : a ∈ x) :
    a < 2 ^ (bitSize x + 1) := by
  have haSize : a < 2 ^ a.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size_self a
  exact haSize.trans_le (Nat.pow_le_pow_right (by omega)
    (by have := bits_length_add_one_le_bitSize_of_mem ha; omega))

theorem length_lt_two_pow_bitSize_add_one (x : List ℕ) :
    x.length < 2 ^ (bitSize x + 1) := by
  have hlen := length_le_bitSize x
  have hpow := Nat.lt_two_pow_self (n := bitSize x)
  exact hlen.trans_lt (hpow.trans_le
    (Nat.pow_le_pow_right (by omega) (by omega)))

end Lax51Proofs.Encoding
end

-- Module 279/1686: Mathproof.Meta.Problem18RAMLax51ProofsMicrocode20261001
-- Third-party (see NOTICE B6): Adapted from Lax archive submission 51, RAM-TM (https://github.com/szymtor/RAM-TM@6fe5a3d94f6c2da46cc2c5ab98cd36997b130737), by Szymon Toruńczyk and Codex 5.6, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
Proof-internal accumulator microcode for the Turing simulator. Based on the
Lax13 accumulator semantics at d35ba57ad420ce6a6d3c763aa7f6a4a8be1d406d,
with a word-complement operation added for the cell-to-cell translation.

This is NOT the public RAM model. Public programs and executions use
`Lax13.Ram`; a separate checked translation must connect them to this
intermediate language. The accumulator is represented by a Turing work tape.
-/

set_option autoImplicit false

namespace Lax51Proofs.Microcode

/-- An operand: a literal, the contents of a memory cell, or the
contents of the cell addressed by a memory cell. -/
inductive Op
  /-- The literal number `n`. -/
  | lit (n : ℕ)
  /-- The contents of cell `a`. -/
  | mem (a : ℕ)
  /-- The contents of the cell whose address is the contents of cell
  `a`. -/
  | ind (a : ℕ)

/-- An instruction: tape transfers, accumulator transfers, arithmetic,
bitwise operations, jumps, and halting. -/
inductive Instr
  /-- Read the next number of the input tape into cell `a`. -/
  | read (a : ℕ)
  /-- Append the value of the operand to the output tape. -/
  | write (o : Op)
  /-- Load the operand into the accumulator. -/
  | load (o : Op)
  /-- Store the accumulator into cell `a`. -/
  | store (a : ℕ)
  /-- Store the accumulator into the cell addressed by cell `a`. -/
  | storeInd (a : ℕ)
  /-- Add the operand to the accumulator, wrapping around modulo
  `2 ^ w`. -/
  | add (o : Op)
  /-- Subtract the operand from the accumulator, truncated at zero
  rather than wrapping around. -/
  | sub (o : Op)
  /-- Multiply the accumulator by the operand, wrapping around modulo
  `2 ^ w`. -/
  | mul (o : Op)
  /-- Divide the accumulator by the operand, rounding towards zero;
  division by zero yields zero. -/
  | div (o : Op)
  /-- Replace the accumulator by its bitwise conjunction with the
  operand. -/
  | and (o : Op)
  /-- Replace the accumulator by its bitwise disjunction with the
  operand. -/
  | or (o : Op)
  /-- Replace the accumulator by its bitwise exclusive or with the
  operand. -/
  | xor (o : Op)
  /-- Complement the accumulator's low word; the operand is ignored. -/
  | compl (o : Op)
  /-- Shift the accumulator left by the operand many bits, wrapping
  around modulo `2 ^ w`; a shift by `w` or more yields zero. -/
  | shiftl (o : Op)
  /-- Shift the accumulator right by the operand many bits, discarding
  the bits shifted out. -/
  | shiftr (o : Op)
  /-- Continue at instruction `l`. -/
  | jump (l : ℕ)
  /-- Continue at instruction `l` if the accumulator is zero. -/
  | jzero (l : ℕ)
  /-- Continue at instruction `l` if the accumulator is positive. -/
  | jgtz (l : ℕ)
  /-- Halt. -/
  | halt

/-- A program: a finite sequence of instructions, numbered from `0`. -/
abbrev Program : Type := List Instr

/-- A machine state: the program counter, the accumulator, the contents
of every memory cell, the part of the input tape not yet read, and the
output tape written so far. -/
structure State where
  /-- The number of the instruction to be executed next. -/
  pc : ℕ
  /-- The accumulator. -/
  acc : ℕ
  /-- The contents of the memory cells; only the cells with number below
  `2 ^ w` are ever addressed. -/
  mem : ℕ → ℕ
  /-- The numbers still to be read from the input tape. -/
  inp : List ℕ
  /-- The numbers written to the output tape so far. -/
  out : List ℕ

/-- The value of an operand in a memory, at word length `w`: every
address is taken modulo `2 ^ w` before the cell it names is read. -/
def Op.value (w : ℕ) : Op → (ℕ → ℕ) → ℕ
  | lit n, _ => n
  | mem a, m => m (a % 2 ^ w)
  | ind a, m => m (m (a % 2 ^ w) % 2 ^ w)

/-- The memory `m` with cell `a` set to `v`, at word length `w`: the
address and the value written are both taken modulo `2 ^ w`. -/
def setCell (w : ℕ) (m : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ :=
  fun b => if b = a % 2 ^ w then v % 2 ^ w else m b

/-- The effect of one instruction on the state at word length `w`, or
`none` if it halts the machine, which a `halt` instruction and a read
from an exhausted input tape do. Every value produced is reduced modulo
`2 ^ w` and every address used is reduced modulo `2 ^ w`. -/
def Instr.effect (w : ℕ) : Instr → State → Option State
  | read a, s =>
      s.inp.head?.map fun v =>
        { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := s.inp.tail }
  | write o, s =>
      some { s with pc := s.pc + 1, out := s.out ++ [o.value w s.mem % 2 ^ w] }
  | load o, s => some { s with pc := s.pc + 1, acc := o.value w s.mem % 2 ^ w }
  | store a, s => some { s with pc := s.pc + 1, mem := setCell w s.mem a s.acc }
  | storeInd a, s =>
      some { s with pc := s.pc + 1, mem := setCell w s.mem (s.mem (a % 2 ^ w)) s.acc }
  | add o, s => some { s with pc := s.pc + 1, acc := (s.acc + o.value w s.mem) % 2 ^ w }
  | sub o, s => some { s with pc := s.pc + 1, acc := (s.acc - o.value w s.mem) % 2 ^ w }
  | mul o, s => some { s with pc := s.pc + 1, acc := (s.acc * o.value w s.mem) % 2 ^ w }
  | div o, s => some { s with pc := s.pc + 1, acc := (s.acc / o.value w s.mem) % 2 ^ w }
  | and o, s => some { s with pc := s.pc + 1, acc := Nat.land s.acc (o.value w s.mem) % 2 ^ w }
  | or o, s => some { s with pc := s.pc + 1, acc := Nat.lor s.acc (o.value w s.mem) % 2 ^ w }
  | xor o, s => some { s with pc := s.pc + 1, acc := Nat.xor s.acc (o.value w s.mem) % 2 ^ w }
  | compl _, s =>
      some { s with pc := s.pc + 1, acc := (2 ^ w - 1 - s.acc % 2 ^ w) % 2 ^ w }
  | shiftl o, s =>
      some { s with pc := s.pc + 1, acc := s.acc * 2 ^ o.value w s.mem % 2 ^ w }
  | shiftr o, s =>
      some { s with pc := s.pc + 1, acc := s.acc / 2 ^ o.value w s.mem % 2 ^ w }
  | jump l, s => some { s with pc := l }
  | jzero l, s => some { s with pc := if s.acc = 0 then l else s.pc + 1 }
  | jgtz l, s => some { s with pc := if 0 < s.acc then l else s.pc + 1 }
  | halt, _ => none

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

/-- The initial state on input `x`: program counter and accumulator
zero, all memory cells zero, the input word on the input tape, the
output tape empty. -/
def initState (x : List ℕ) : State where
  pc := 0
  acc := 0
  mem := fun _ => 0
  inp := x
  out := []

/-- Started on input `x` at word length `w`, the machine executes
exactly `t` instructions and then halts, having written the word `y` to
its output tape. -/
def RunsTo (w : ℕ) (p : Program) (x y : List ℕ) (t : ℕ) : Prop :=
  ∃ s : State, run w p t (initState x) = some s ∧ step w p s = none ∧ s.out = y

end Lax51Proofs.Microcode
end

-- Module 280/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseMemory20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51Proofs.Microcode

/-- A finite association list representing the nonzero/touched fragment of
RAM memory. Missing cells read as zero. -/
def SparseMemory := List (ℕ × ℕ)

def SparseMemory.read : SparseMemory → ℕ → ℕ
  | [], _ => 0
  | (a, v) :: m, b => if b = a then v else SparseMemory.read m b

/-- Replace the first binding for an address, or insert a new binding. -/
def SparseMemory.put : SparseMemory → ℕ → ℕ → SparseMemory
  | [], a, v => [(a, v)]
  | (b, u) :: m, a, v =>
      if a = b then (a, v) :: m else (b, u) :: SparseMemory.put m a v

@[simp] theorem SparseMemory.read_nil (a : ℕ) : SparseMemory.read [] a = 0 := rfl

/-- Word-normalized sparse write, matching the RAM's address and value
normalization.  The sparse representation is a write log: the newest binding
is prepended, and `read` selects the first matching address.  Keeping stale
bindings is extensionally harmless and makes a concrete TM write a constant
number of word transfers instead of a scan through memory. -/
def SparseMemory.write (w : ℕ) (m : SparseMemory) (a v : ℕ) : SparseMemory :=
  (a % 2 ^ w, v % 2 ^ w) :: m

theorem SparseMemory.read_write (w : ℕ) (m : SparseMemory) (a v b : ℕ) :
    (m.write w a v).read b =
      if b = a % 2 ^ w then v % 2 ^ w else m.read b := by
  simp [SparseMemory.write, SparseMemory.read]

theorem SparseMemory.write_toMem (w : ℕ) (m : SparseMemory) (a v : ℕ) :
    (m.write w a v).read = setCell w m.read a v := by
  funext b
  simp [SparseMemory.read_write, setCell]

theorem SparseMemory.write_length_le (w : ℕ) (m : SparseMemory) (a v : ℕ) :
    (m.write w a v).length ≤ m.length + 1 :=
  by simp [SparseMemory.write]

/-- A RAM state whose memory is represented sparsely. -/
structure SparseState where
  pc : ℕ
  acc : ℕ
  mem : SparseMemory
  inp : List ℕ
  out : List ℕ

def SparseState.toState (s : SparseState) : State where
  pc := s.pc
  acc := s.acc
  mem := s.mem.read
  inp := s.inp
  out := s.out

@[simp] theorem SparseState.toState_pc (s : SparseState) : s.toState.pc = s.pc := rfl
@[simp] theorem SparseState.toState_acc (s : SparseState) : s.toState.acc = s.acc := rfl
@[simp] theorem SparseState.toState_mem (s : SparseState) : s.toState.mem = s.mem.read := rfl
@[simp] theorem SparseState.toState_inp (s : SparseState) : s.toState.inp = s.inp := rfl
@[simp] theorem SparseState.toState_out (s : SparseState) : s.toState.out = s.out := rfl

def sparseInitState (x : List ℕ) : SparseState where
  pc := 0
  acc := 0
  mem := []
  inp := x
  out := []

@[simp] theorem sparseInitState_toState (x : List ℕ) :
    (sparseInitState x).toState = initState x := by
  rfl

def sparseValue (w : ℕ) (o : Op) (m : SparseMemory) : ℕ :=
  o.value w m.read

def sparseEffect (w : ℕ) : Instr → SparseState → Option SparseState
  | .read a, s =>
      s.inp.head?.map fun v =>
        { s with pc := s.pc + 1, mem := s.mem.write w a v, inp := s.inp.tail }
  | .write o, s =>
      some { s with pc := s.pc + 1, out := s.out ++ [sparseValue w o s.mem % 2 ^ w] }
  | .load o, s =>
      some { s with pc := s.pc + 1, acc := sparseValue w o s.mem % 2 ^ w }
  | .store a, s =>
      some { s with pc := s.pc + 1, mem := s.mem.write w a s.acc }
  | .storeInd a, s =>
      some { s with pc := s.pc + 1, mem := s.mem.write w (s.mem.read (a % 2 ^ w)) s.acc }
  | .add o, s =>
      some { s with pc := s.pc + 1, acc := (s.acc + sparseValue w o s.mem) % 2 ^ w }
  | .sub o, s =>
      some { s with pc := s.pc + 1, acc := (s.acc - sparseValue w o s.mem) % 2 ^ w }
  | .mul o, s =>
      some { s with pc := s.pc + 1, acc := (s.acc * sparseValue w o s.mem) % 2 ^ w }
  | .div o, s =>
      some { s with pc := s.pc + 1, acc := (s.acc / sparseValue w o s.mem) % 2 ^ w }
  | .and o, s =>
      some { s with pc := s.pc + 1, acc := Nat.land s.acc (sparseValue w o s.mem) % 2 ^ w }
  | .or o, s =>
      some { s with pc := s.pc + 1, acc := Nat.lor s.acc (sparseValue w o s.mem) % 2 ^ w }
  | .xor o, s =>
      some { s with pc := s.pc + 1, acc := Nat.xor s.acc (sparseValue w o s.mem) % 2 ^ w }
  | .compl _, s =>
      some { s with pc := s.pc + 1, acc := (2 ^ w - 1 - s.acc % 2 ^ w) % 2 ^ w }
  | .shiftl o, s =>
      some { s with pc := s.pc + 1, acc := s.acc * 2 ^ sparseValue w o s.mem % 2 ^ w }
  | .shiftr o, s =>
      some { s with pc := s.pc + 1, acc := s.acc / 2 ^ sparseValue w o s.mem % 2 ^ w }
  | .jump l, s => some { s with pc := l }
  | .jzero l, s => some { s with pc := if s.acc = 0 then l else s.pc + 1 }
  | .jgtz l, s => some { s with pc := if 0 < s.acc then l else s.pc + 1 }
  | .halt, _ => none

theorem sparseEffect_toState (w : ℕ) (i : Instr) (s : SparseState) :
    Option.map SparseState.toState (sparseEffect w i s) = i.effect w s.toState := by
  cases i <;> simp [sparseEffect, Instr.effect, sparseValue, SparseState.toState,
    SparseMemory.write_toMem]
  case read a => cases s.inp <;> simp [sparseEffect, Instr.effect, SparseState.toState,
    SparseMemory.write_toMem]

/-- One RAM instruction can introduce at most one new sparse-memory binding. -/
theorem sparseEffect_mem_length_le {w : ℕ} {i : Instr} {s s' : SparseState}
    (h : sparseEffect w i s = some s') : s'.mem.length ≤ s.mem.length + 1 := by
  cases i <;> simp [sparseEffect] at h
  case read a =>
    cases hin : s.inp with
    | nil => simp [hin] at h
    | cons v xs =>
      simp [hin] at h
      subst s'
      exact SparseMemory.write_length_le w s.mem a v
  all_goals
    subst s'
    simp only [SparseState.mem]
    first
    | exact SparseMemory.write_length_le _ _ _ _
    | omega

def sparseStep (w : ℕ) (p : Program) (s : SparseState) : Option SparseState :=
  p[s.pc]?.bind fun i => sparseEffect w i s

theorem sparseStep_toState (w : ℕ) (p : Program) (s : SparseState) :
    Option.map SparseState.toState (sparseStep w p s) = step w p s.toState := by
  simp only [sparseStep, step, SparseState.toState_pc]
  cases hfetch : p[s.pc]? with
  | none => simp [hfetch]
  | some i => simp [hfetch, sparseEffect_toState]

theorem sparseStep_mem_length_le {w : ℕ} {p : Program} {s s' : SparseState}
    (h : sparseStep w p s = some s') : s'.mem.length ≤ s.mem.length + 1 := by
  unfold sparseStep at h
  cases hi : p[s.pc]? with
  | none => simp [hi] at h
  | some i =>
    simp [hi] at h
    exact sparseEffect_mem_length_le (w := w) (i := i) (s := s) h

def sparseRun (w : ℕ) (p : Program) : ℕ → SparseState → Option SparseState
  | 0, s => some s
  | t + 1, s => (sparseStep w p s).bind (sparseRun w p t)

theorem sparseRun_toState (w : ℕ) (p : Program) (t : ℕ) (s : SparseState) :
    Option.map SparseState.toState (sparseRun w p t s) = run w p t s.toState := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      simp only [sparseRun, run]
      cases hs : sparseStep w p s with
      | none =>
        have hdense : step w p s.toState = none := by
          have h := sparseStep_toState w p s
          simpa [hs] using h.symm
        simp [hs, hdense]
      | some s' =>
        have hdense : step w p s.toState = some s'.toState := by
          have h := sparseStep_toState w p s
          simpa [hs] using h.symm
        simp [hs, hdense, ih]

/-- After `t` instructions, sparse memory has grown by at most `t` cells. -/
theorem sparseRun_mem_length_le {w : ℕ} {p : Program} {t : ℕ} {s s' : SparseState}
    (h : sparseRun w p t s = some s') : s'.mem.length ≤ s.mem.length + t := by
  induction t generalizing s with
  | zero =>
      simp [sparseRun] at h
      subst s'
      omega
  | succ t ih =>
      simp only [sparseRun] at h
      cases hs : sparseStep w p s with
      | none => simp [hs] at h
      | some s₁ =>
        simp [hs] at h
        have hone := sparseStep_mem_length_le hs
        have hrest := ih (s := s₁) h
        omega

theorem sparseRun_init_mem_length_le {w : ℕ} {p : Program} {x : List ℕ}
    {t : ℕ} {s : SparseState} (h : sparseRun w p t (sparseInitState x) = some s) :
    s.mem.length ≤ t := by
  simpa [sparseInitState] using sparseRun_mem_length_le h

/-- Every concrete RAM run has a finite sparse-memory execution with the same
control, tapes and extensional memory. -/
theorem sparseRun_exists_of_run {w : ℕ} {p : Program} {x : List ℕ} {t : ℕ}
    {s : State} (h : run w p t (initState x) = some s) :
    ∃ ss, sparseRun w p t (sparseInitState x) = some ss ∧ ss.toState = s := by
  have hm := sparseRun_toState w p t (sparseInitState x)
  rw [sparseInitState_toState, h] at hm
  cases hs : sparseRun w p t (sparseInitState x) with
  | none => simp [hs] at hm
  | some ss =>
      simp [hs] at hm
      exact ⟨ss, rfl, hm⟩

/-- A halting dense execution has an exactly corresponding halting sparse
execution, with the same output and at most one memory binding per step. -/
theorem sparse_halts_of_runsTo {w : ℕ} {p : Program} {x y : List ℕ} {t : ℕ}
    (h : RunsTo w p x y t) :
    ∃ ss, sparseRun w p t (sparseInitState x) = some ss ∧
      sparseStep w p ss = none ∧ ss.out = y ∧ ss.mem.length ≤ t := by
  rcases h with ⟨s, hrun, hhalt, hout⟩
  rcases sparseRun_exists_of_run hrun with ⟨ss, hsrun, hstate⟩
  have hstepMap := sparseStep_toState w p ss
  rw [hstate, hhalt] at hstepMap
  have hshalt : sparseStep w p ss = none := by
    cases hs : sparseStep w p ss with
    | none => rfl
    | some ss' => simp [hs] at hstepMap
  refine ⟨ss, hsrun, hshalt, ?_, sparseRun_init_mem_length_le hsrun⟩
  simpa [← hstate] using hout

end Lax51Proofs.RamToTM
end

-- Module 281/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMPolynomialBounds20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Polynomial

/-- Natural-coefficient polynomials are monotone on natural arguments. -/
theorem polynomial_eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- A concrete coefficient sum used to dominate a natural-coefficient
polynomial by one monomial. -/
def polyCoeffSum (p : Polynomial ℕ) : ℕ :=
  p.support.sum p.coeff

theorem polynomial_eval_le_coeffSum_mul (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ polyCoeffSum p * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum]
  calc
    p.sum (fun i a => a * n ^ i) ≤
        p.support.sum (fun i => p.coeff i * (n + 1) ^ p.natDegree) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (by omega) i).trans
        (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp i hi))
    _ = polyCoeffSum p * (n + 1) ^ p.natDegree := by
      rw [polyCoeffSum, Finset.sum_mul]

/-- Every natural-coefficient polynomial is bounded by the especially
simple polynomial `C coeffSum * (X + 1)^natDegree`.  This normal form is
what the reverse TM interpreter computes as its word budget. -/
noncomputable def polynomialSimpleMajorant (p : Polynomial ℕ) : Polynomial ℕ :=
  C (polyCoeffSum p) * (X + 1) ^ p.natDegree

@[simp] theorem polynomialSimpleMajorant_eval (p : Polynomial ℕ) (n : ℕ) :
    (polynomialSimpleMajorant p).eval n =
      polyCoeffSum p * (n + 1) ^ p.natDegree := by
  simp [polynomialSimpleMajorant]

theorem polynomial_eval_le_simpleMajorant (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (polynomialSimpleMajorant p).eval n := by
  simpa using polynomial_eval_le_coeffSum_mul p n

end Lax51Proofs.RamToTM
end

-- Module 282/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFixedWord20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

/-- Decode a least-significant-bit-first Boolean word.  Unlike
`Computability.decodeNat`, trailing zeroes are significant syntactically but
do not change the represented value. -/
def bitsValue : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (bitsValue bs)

/-- The low `w` bits of `n`, padded to exactly `w` bits. -/
def fixedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => n.bodd :: fixedBits w n.div2

@[simp] theorem fixedBits_length (w n : ℕ) : (fixedBits w n).length = w := by
  induction w generalizing n <;> simp [fixedBits, *]

theorem bit_mod_two_pow (b : Bool) (n w : ℕ) :
    Nat.bit b (n % 2 ^ w) = Nat.bit b n % 2 ^ (w + 1) := by
  simp only [Nat.bit_val, pow_succ]
  let M := 2 ^ w
  have hM : 0 < M := by simp [M]
  have hn : n % M < M := Nat.mod_lt _ hM
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have hsmall : 2 * (n % M) + b.toNat < M * 2 := by omega
  rw [← Nat.mod_eq_of_lt hsmall]
  simpa [M, Nat.mul_comm, Nat.ModEq] using
    (Nat.ModEq.mul_left' 2 (Nat.mod_modEq n M)).add
      (Nat.ModEq.rfl : b.toNat ≡ b.toNat [MOD 2 * M])

@[simp] theorem bitsValue_fixedBits (w n : ℕ) :
    bitsValue (fixedBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [fixedBits, bitsValue, Nat.mod_one]
  | succ w ih =>
      simp only [fixedBits, bitsValue, ih]
      rw [bit_mod_two_pow, Nat.bit_bodd_div2]

theorem bitsValue_fixedBits_of_lt {w n : ℕ} (h : n < 2 ^ w) :
    bitsValue (fixedBits w n) = n := by
  simp [bitsValue_fixedBits, Nat.mod_eq_of_lt h]

theorem bitsValue_injective_of_length : ∀ {xs ys : List Bool},
    xs.length = ys.length → bitsValue xs = bitsValue ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hval => by
      have hxy : x = y := by
        have := congrArg Nat.bodd hval
        simpa [bitsValue, Nat.bodd_bit] using this
      have htail : bitsValue xs = bitsValue ys := by
        have := congrArg Nat.div2 hval
        simpa [bitsValue, Nat.div2_bit] using this
      subst y
      have hlen' : xs.length = ys.length := by simpa using hlen
      exact congrArg (x :: ·) (bitsValue_injective_of_length hlen' htail)

@[simp] theorem fixedBits_mod_word (w n : ℕ) :
    fixedBits w (n % 2 ^ w) = fixedBits w n := by
  apply bitsValue_injective_of_length
  · simp
  · simp [Nat.mod_eq_of_lt (Nat.mod_lt n (Nat.two_pow_pos w))]

/-- Bitwise Boolean mapping has the expected natural-number semantics on
fixed-width words. -/
def zipBits (f : Bool → Bool → Bool) : List Bool → List Bool → List Bool
  | a :: as, b :: bs => f a b :: zipBits f as bs
  | _, _ => []

theorem fixedBits_land (w a b : ℕ) :
    fixedBits w (Nat.land a b) = zipBits (· && ·) (fixedBits w a) (fixedBits w b) := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
      rw [← Nat.bit_bodd_div2 a, ← Nat.bit_bodd_div2 b]
      change fixedBits (w + 1)
          (Nat.bit a.bodd a.div2 &&& Nat.bit b.bodd b.div2) = _
      rw [Nat.land_bit]
      simp only [fixedBits, Nat.bodd_bit, Nat.div2_bit, zipBits]
      exact congrArg ((a.bodd && b.bodd) :: ·) (ih a.div2 b.div2)

theorem fixedBits_lor (w a b : ℕ) :
    fixedBits w (Nat.lor a b) = zipBits (· || ·) (fixedBits w a) (fixedBits w b) := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
      rw [← Nat.bit_bodd_div2 a, ← Nat.bit_bodd_div2 b]
      change fixedBits (w + 1)
          (Nat.bit a.bodd a.div2 ||| Nat.bit b.bodd b.div2) = _
      rw [Nat.lor_bit]
      simp only [fixedBits, Nat.bodd_bit, Nat.div2_bit, zipBits]
      exact congrArg ((a.bodd || b.bodd) :: ·) (ih a.div2 b.div2)

theorem fixedBits_xor (w a b : ℕ) :
    fixedBits w (Nat.xor a b) = zipBits xor (fixedBits w a) (fixedBits w b) := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
      rw [← Nat.bit_bodd_div2 a, ← Nat.bit_bodd_div2 b]
      change fixedBits (w + 1)
          (Nat.bit a.bodd a.div2 ^^^ Nat.bit b.bodd b.div2) = _
      rw [Nat.xor_bit]
      simp only [fixedBits, Nat.bodd_bit, Nat.div2_bit, zipBits]
      exact congrArg ((xor a.bodd b.bodd) :: ·) (ih a.div2 b.div2)

/-- Complementing a fixed-width bit list flips every bit within its width. -/
theorem bitsValue_complement_add (bs : List Bool) :
    bitsValue (bs.map Bool.not) + bitsValue bs + 1 = 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsValue]
  | cons b bs ih =>
      cases b <;> simp [bitsValue, Nat.bit_val, pow_succ] at * <;> omega

theorem zipBits_complement (as bs : List Bool) (h : as.length = bs.length) :
    zipBits (fun a _ => !a) as bs = as.map Bool.not := by
  induction as generalizing bs with
  | nil => simp [zipBits]
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs => simp [zipBits, ih bs (by simpa using h)]

theorem fixedBits_complement (w a b : Nat) :
    fixedBits w (2 ^ w - 1 - a % 2 ^ w) =
      zipBits (fun a _ => !a) (fixedBits w a) (fixedBits w b) := by
  rw [zipBits_complement _ _ (by simp)]
  apply bitsValue_injective_of_length
  · simp
  · have h := bitsValue_complement_add (fixedBits w a)
    simp only [bitsValue_fixedBits, fixedBits_length] at h ⊢
    have hpos := Nat.two_pow_pos w
    have hlt : 2 ^ w - 1 - a % 2 ^ w < 2 ^ w := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- One-bit full adder, returning `(sum, carry)`. -/
def fullAdder (a b carry : Bool) : Bool × Bool :=
  (xor (xor a b) carry, (a && b) || (carry && xor a b))

theorem fullAdder_value (a b carry : Bool) :
    (fullAdder a b carry).1.toNat + 2 * (fullAdder a b carry).2.toNat =
      a.toNat + b.toNat + carry.toNat := by
  cases a <;> cases b <;> cases carry <;> decide

/-- Ripple-carry addition. It deliberately discards the final carry, so on
two `w`-bit inputs it computes addition modulo `2^w`. -/
def addBits : List Bool → List Bool → Bool → List Bool
  | a :: as, b :: bs, carry =>
      let q := fullAdder a b carry
      q.1 :: addBits as bs q.2
  | _, _, _ => []

theorem addBits_length_of_eq {as bs : List Bool} (carry : Bool)
    (h : as.length = bs.length) : (addBits as bs carry).length = as.length := by
  induction as generalizing bs carry with
  | nil => simp [addBits]
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp at h
        simp [addBits, ih _ h]

theorem div2_add_carry (a b : ℕ) (carry : Bool) :
    (a + b + carry.toNat).div2 =
      a.div2 + b.div2 + (fullAdder a.bodd b.bodd carry).2.toNat := by
  have ha := Nat.bodd_add_div2 a
  have hb := Nat.bodd_add_div2 b
  have hf := fullAdder_value a.bodd b.bodd carry
  cases hca : a.bodd <;> cases hcb : b.bodd <;> cases carry <;>
    simp_all [Nat.div2_val, fullAdder] <;> omega

theorem bodd_add_carry (a b : ℕ) (carry : Bool) :
    (a + b + carry.toNat).bodd = (fullAdder a.bodd b.bodd carry).1 := by
  cases carry <;> simp [fullAdder, Nat.bodd_add, Bool.xor_assoc]

theorem fixedBits_add_carry (w a b : ℕ) (carry : Bool) :
    fixedBits w (a + b + carry.toNat) =
      addBits (fixedBits w a) (fixedBits w b) carry := by
  induction w generalizing a b carry with
  | zero => rfl
  | succ w ih =>
      simp only [fixedBits, addBits]
      rw [bodd_add_carry, div2_add_carry, ih]

theorem fixedBits_add (w a b : ℕ) :
    fixedBits w (a + b) = addBits (fixedBits w a) (fixedBits w b) false := by
  simpa using fixedBits_add_carry w a b false

/-- One-bit full subtractor, returning `(difference, borrow)`. -/
def fullSubtractor (a b borrow : Bool) : Bool × Bool :=
  (xor (xor a b) borrow,
    ((!a) && (b || borrow)) || (b && borrow))

theorem fullSubtractor_value (a b borrow : Bool) :
    a.toNat + 2 * (fullSubtractor a b borrow).2.toNat =
      b.toNat + borrow.toNat + (fullSubtractor a b borrow).1.toNat := by
  cases a <;> cases b <;> cases borrow <;> decide

def subBits : List Bool → List Bool → Bool → List Bool
  | a :: as, b :: bs, borrow =>
      let q := fullSubtractor a b borrow
      q.1 :: subBits as bs q.2
  | _, _, _ => []

def subBorrowOut : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, borrow =>
      subBorrowOut as bs (fullSubtractor a b borrow).2
  | _, _, borrow => borrow

theorem subBits_length_of_eq {as bs : List Bool} (borrow : Bool)
    (h : as.length = bs.length) : (subBits as bs borrow).length = as.length := by
  induction as generalizing bs borrow with
  | nil =>
      cases bs <;> simp [subBits] at h ⊢
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp at h
          simp [subBits, ih _ h]

theorem subBits_value_identity {as bs : List Bool} (borrow : Bool)
    (h : as.length = bs.length) :
    bitsValue as + 2 ^ as.length * (subBorrowOut as bs borrow).toNat =
      bitsValue bs + borrow.toNat + bitsValue (subBits as bs borrow) := by
  induction as generalizing bs borrow with
  | nil =>
      cases bs with
      | nil => simp [bitsValue, subBits, subBorrowOut]
      | cons _ _ => simp at h
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp at h
          have ht := ih (borrow := (fullSubtractor a b borrow).2)
            (bs := bs) h
          have hf := fullSubtractor_value a b borrow
          simp only [bitsValue, subBits, subBorrowOut, List.length_cons, pow_succ]
          simp only [bitsValue, Nat.bit_val] at ht ⊢
          nlinarith

@[simp] theorem subBits_length_fixed (w a b : ℕ) (borrow : Bool) :
    (subBits (fixedBits w a) (fixedBits w b) borrow).length = w := by
  induction w generalizing a b borrow <;> simp [fixedBits, subBits, *]

theorem sub_borrow_head_tail (a b : ℕ) (borrow : Bool)
    (h : b + borrow.toNat ≤ a) :
    let d := a - (b + borrow.toNat)
    d.bodd = (fullSubtractor a.bodd b.bodd borrow).1 ∧
      d.div2 = a.div2 -
        (b.div2 + (fullSubtractor a.bodd b.bodd borrow).2.toNat) ∧
      b.div2 + (fullSubtractor a.bodd b.bodd borrow).2.toNat ≤ a.div2 := by
  let d := a - (b + borrow.toNat)
  have hd : b + borrow.toNat + d = a := by
    dsimp [d]
    omega
  have ha := Nat.bodd_add_div2 a
  have hb := Nat.bodd_add_div2 b
  have hd' := Nat.bodd_add_div2 d
  have hf := fullSubtractor_value a.bodd b.bodd borrow
  have hhead : d.bodd = (fullSubtractor a.bodd b.bodd borrow).1 := by
    cases hba : a.bodd <;> cases hbb : b.bodd <;> cases hbd : d.bodd <;>
      cases borrow <;> simp_all [fullSubtractor] <;> omega
  have hquot :
      a.div2 = b.div2 +
        (fullSubtractor a.bodd b.bodd borrow).2.toNat + d.div2 := by
    cases hba : a.bodd <;> cases hbb : b.bodd <;> cases hbd : d.bodd <;>
      cases borrow <;> simp_all [fullSubtractor] <;> omega
  refine ⟨hhead, ?_, ?_⟩
  · rw [hquot, Nat.add_sub_cancel_left]
  · rw [hquot]
    omega

theorem fixedBits_sub_borrow (w a b : ℕ) (borrow : Bool)
    (h : b + borrow.toNat ≤ a) :
    fixedBits w (a - (b + borrow.toNat)) =
      subBits (fixedBits w a) (fixedBits w b) borrow := by
  induction w generalizing a b borrow with
  | zero => rfl
  | succ w ih =>
      obtain ⟨hhead, htail, hnext⟩ := sub_borrow_head_tail a b borrow h
      simp only [fixedBits, subBits]
      rw [hhead, htail]
      apply congrArg ((fullSubtractor a.bodd b.bodd borrow).1 :: ·)
      exact ih _ _ _ hnext

theorem fixedBits_sub_of_le (w : ℕ) {a b : ℕ} (h : b ≤ a) :
    fixedBits w (a - b) = subBits (fixedBits w a) (fixedBits w b) false := by
  simpa using fixedBits_sub_borrow w a b false (by simpa using h)

theorem subBorrowOut_fixed_false (w : ℕ) {a b : ℕ} (borrow : Bool)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hba : b + borrow.toNat ≤ a) :
    subBorrowOut (fixedBits w a) (fixedBits w b) borrow = false := by
  induction w generalizing a b borrow with
  | zero =>
      simp at ha hb
      subst a
      subst b
      cases borrow <;> simp_all [subBorrowOut, fixedBits]
  | succ w ih =>
      obtain ⟨_, _, hnext⟩ := sub_borrow_head_tail a b borrow hba
      have ha' : a.div2 < 2 ^ w := by
        change a / 2 < 2 ^ w
        rw [pow_succ] at ha
        omega
      have hb' : b.div2 < 2 ^ w := by
        change b / 2 < 2 ^ w
        rw [pow_succ] at hb
        omega
      simp only [fixedBits, subBorrowOut]
      exact ih _ ha' hb' hnext

theorem subBorrowOut_fixed_false_of_le (w : ℕ) {a b : ℕ}
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hba : b ≤ a) :
    subBorrowOut (fixedBits w a) (fixedBits w b) false = false := by
  exact subBorrowOut_fixed_false w false ha hb (by simpa using hba)

theorem subBorrowOut_fixed_eq_decide_lt (w a b : ℕ)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    subBorrowOut (fixedBits w a) (fixedBits w b) false = decide (a < b) := by
  by_cases hlt : a < b
  · have hi := subBits_value_identity false
      (show (fixedBits w a).length = (fixedBits w b).length by simp)
    rw [bitsValue_fixedBits_of_lt ha, bitsValue_fixedBits_of_lt hb] at hi
    cases hout : subBorrowOut (fixedBits w a) (fixedBits w b) false
    · simp [hout] at hi
      omega
    · simp [hlt]
  · have hout := subBorrowOut_fixed_false_of_le w ha hb (Nat.le_of_not_gt hlt)
    simp [hlt, hout]

theorem fixedBits_bitsValue (xs : List Bool) :
    fixedBits xs.length (bitsValue xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp [fixedBits, bitsValue, ih]

theorem fixedBits_take (k w n : ℕ) :
    (fixedBits w n).take k = fixedBits (min k w) n := by
  induction k generalizing w n with
  | zero => simp [fixedBits]
  | succ k ih =>
      cases w with
      | zero => simp [fixedBits]
      | succ w => simp [fixedBits, ih, Nat.succ_min_succ]

/-- Fixed-width left shift by one bit. -/
def shiftLeftBits : List Bool → List Bool
  | [] => []
  | x :: xs => false :: (x :: xs).take xs.length

/-- Shift a fixed-width word left and install a new least-significant bit.
This is the arithmetic update used by one round of restoring division. -/
def shiftInBit (bit : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => bit :: (x :: xs).take xs.length

@[simp] theorem shiftInBit_length (bit : Bool) (bits : List Bool) :
    (shiftInBit bit bits).length = bits.length := by
  cases bits <;> simp [shiftInBit]

@[simp] theorem shiftLeftBits_length (xs : List Bool) :
    (shiftLeftBits xs).length = xs.length := by
  cases xs <;> simp [shiftLeftBits]

theorem shiftLeftBits_fixed (w n : ℕ) :
    shiftLeftBits (fixedBits w n) = fixedBits w (2 * n) := by
  cases w with
  | zero => rfl
  | succ w =>
      simp only [fixedBits]
      rw [shiftLeftBits]
      simp only [fixedBits_length]
      change false :: (n.bodd :: fixedBits w n.div2).take w =
        (2 * n).bodd :: fixedBits w (2 * n).div2
      rw [show n.bodd :: fixedBits w n.div2 = fixedBits (w + 1) n by rfl,
        fixedBits_take]
      simp [Nat.div2_val]

theorem shiftInBit_fixed (w r : ℕ) (bit : Bool) :
    shiftInBit bit (fixedBits (w + 1) r) =
      fixedBits (w + 1) (2 * r + bit.toNat) := by
  simp only [fixedBits, shiftInBit, fixedBits_length]
  rw [show r.bodd :: fixedBits w r.div2 = fixedBits (w + 1) r by rfl,
    fixedBits_take]
  cases bit <;> simp [Nat.div2_val]

@[simp] theorem fixedBits_zero (w : ℕ) :
    fixedBits w 0 = List.replicate w false := by
  induction w <;> simp [fixedBits, List.replicate_succ, *]

/-- Interpret a bit list in most-significant-bit-first order, starting with
an existing prefix accumulator. -/
def msbValueFrom : ℕ → List Bool → ℕ
  | acc, [] => acc
  | acc, b :: bs => msbValueFrom (2 * acc + b.toNat) bs

def msbValue (bits : List Bool) : ℕ := msbValueFrom 0 bits

theorem msbValueFrom_append (acc : ℕ) (xs ys : List Bool) :
    msbValueFrom acc (xs ++ ys) = msbValueFrom (msbValueFrom acc xs) ys := by
  induction xs generalizing acc <;> simp [msbValueFrom, *]

@[simp] theorem msbValue_reverse (xs : List Bool) :
    msbValue xs.reverse = bitsValue xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      change msbValueFrom 0 bs.reverse = bitsValue bs at ih
      simp [msbValue, msbValueFrom_append, msbValueFrom, bitsValue, ih,
        Nat.bit_val]

structure DivisionScan where
  quotient : List Bool
  remainder : ℕ

def divisionScanStep (divisor : ℕ) (s : DivisionScan) (bit : Bool) :
    DivisionScan :=
  let candidate := 2 * s.remainder + bit.toNat
  let quotientBit := decide (divisor ≤ candidate)
  { quotient := quotientBit :: s.quotient,
    remainder := if quotientBit then candidate - divisor else candidate }

def divisionScan (divisor : ℕ) : DivisionScan → List Bool → DivisionScan
  | s, [] => s
  | s, b :: bs => divisionScan divisor (divisionScanStep divisor s b) bs

theorem divisionScanStep_invariant {d : ℕ} (hd : 0 < d)
    (s : DivisionScan) (b : Bool) (hr : s.remainder < d) :
    let s' := divisionScanStep d s b
    bitsValue s'.quotient * d + s'.remainder =
      2 * (bitsValue s.quotient * d + s.remainder) + b.toNat ∧
    s'.remainder < d := by
  simp only [divisionScanStep]
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have hcand : 2 * s.remainder + b.toNat < 2 * d := by omega
  by_cases hle : d ≤ 2 * s.remainder + b.toNat
  · simp [hle, bitsValue, Nat.bit_val]
    constructor
    · have hsub := Nat.sub_add_cancel hle
      ring_nf at hsub ⊢
      omega
    · omega
  · simp [hle, bitsValue, Nat.bit_val]
    constructor
    · ring
    · omega

/-- The trial remainder of restoring division fits in one extra bit. -/
theorem divisionScan_candidate_lt_extra_bit {w d r : ℕ} (b : Bool)
    (hd : d < 2 ^ w) (hr : r < d) :
    2 * r + b.toNat < 2 ^ (w + 1) := by
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  rw [pow_succ]
  omega

theorem divisionScan_invariant {d : ℕ} (hd : 0 < d)
    (bits : List Bool) (s : DivisionScan) (hr : s.remainder < d) :
    let s' := divisionScan d s bits
    bitsValue s'.quotient * d + s'.remainder =
      msbValueFrom (bitsValue s.quotient * d + s.remainder) bits ∧
    s'.remainder < d := by
  induction bits generalizing s with
  | nil => simp [divisionScan, msbValueFrom, hr]
  | cons b bits ih =>
      obtain ⟨hstep, hr'⟩ := divisionScanStep_invariant hd s b hr
      obtain ⟨htail, hr''⟩ := ih (divisionScanStep d s b) hr'
      simp only [divisionScan, msbValueFrom]
      rw [hstep] at htail
      exact ⟨htail, hr''⟩

theorem divisionScan_zero_correct {d : ℕ} (hd : 0 < d) (bits : List Bool) :
    let s := divisionScan d ⟨[], 0⟩ bits
    bitsValue s.quotient = msbValue bits / d ∧
      s.remainder = msbValue bits % d := by
  have hi :
      bitsValue (divisionScan d ⟨[], 0⟩ bits).quotient * d +
          (divisionScan d ⟨[], 0⟩ bits).remainder = msbValue bits ∧
        (divisionScan d ⟨[], 0⟩ bits).remainder < d := by
    simpa [msbValue, bitsValue] using
      (divisionScan_invariant hd bits (⟨[], 0⟩ : DivisionScan) hd)
  let s := divisionScan d ⟨[], 0⟩ bits
  have hdiv : msbValue bits / d = bitsValue s.quotient := by
    apply Nat.div_eq_of_lt_le
    · dsimp [s] at hi ⊢
      nlinarith [hi.1, hi.2]
    · dsimp [s] at hi ⊢
      nlinarith [hi.1, hi.2]
  have hmod : s.remainder = msbValue bits % d := by
    have hcanonical := Nat.div_add_mod (msbValue bits) d
    dsimp [s] at hi ⊢
    rw [hdiv] at hcanonical
    nlinarith [hi.1, hcanonical]
  exact ⟨hdiv.symm, hmod⟩

theorem divisionScan_fixed_correct (w n d : ℕ)
    (hn : n < 2 ^ w) (hd : 0 < d) :
    let s := divisionScan d ⟨[], 0⟩ (fixedBits w n).reverse
    bitsValue s.quotient = n / d ∧ s.remainder = n % d := by
  simpa [bitsValue_fixedBits_of_lt hn] using
    divisionScan_zero_correct hd (fixedBits w n).reverse

end Lax51Proofs.RamToTM
end

-- Module 283/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMBitMacros20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-- Finite local control used by the ripple-carry TM2 statement. -/
structure AddControl where
  carry : Bool
  left : Option Bool
  right : Option Bool
  deriving DecidableEq, Fintype, Inhabited

def AddControl.setLeft (s : AddControl) (a : Option Bool) : AddControl :=
  { s with left := a }

def AddControl.setRight (s : AddControl) (b : Option Bool) : AddControl :=
  { s with right := b }

def AddControl.sumBit (s : AddControl) : Bool :=
  (fullAdder (s.left.getD false) (s.right.getD false) s.carry).1

def AddControl.advance (s : AddControl) : AddControl :=
  { carry := (fullAdder (s.left.getD false) (s.right.getD false) s.carry).2,
    left := none, right := none }

/-- One TM2 statement implementing a complete iteration of ripple-carry
addition. The two operands are popped from their stacks and the result bit is
pushed onto a third (therefore reversed) stack. Empty left input exits to
`done`. Equal operand lengths are an invariant of callers. -/
def addIteration {K Λ : Type} [DecidableEq K]
    (left right result : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ AddControl :=
  .pop left AddControl.setLeft <|
    .branch (fun s => s.left.isNone)
      (.goto fun _ => done)
      (.pop right AddControl.setRight <|
        .push result AddControl.sumBit <|
          .load AddControl.advance <|
            .goto fun _ => loop)

@[simp] theorem stepAux_addIteration_nil {K Λ : Type} [DecidableEq K]
    (left right result : K) (loop done : Λ) (s : AddControl)
    (S : K → List Bool) (hleft : S left = []) :
    TM2.stepAux (addIteration left right result loop done) s S =
      ⟨some done, { s with left := none }, S⟩ := by
  simp [addIteration, AddControl.setLeft, hleft]

theorem stepAux_addIteration_cons {K Λ : Type} [DecidableEq K]
    (left right result : K) (loop done : Λ) (s : AddControl)
    (S : K → List Bool) (a b : Bool) (as bs : List Bool)
    (hleft : S left = a :: as) (hright : S right = b :: bs)
    (hlr : left ≠ right) (hlres : left ≠ result) (hrres : right ≠ result) :
    TM2.stepAux (addIteration left right result loop done) s S =
      ⟨some loop,
        { carry := (fullAdder a b s.carry).2, left := none, right := none },
        Function.update (Function.update (Function.update S left as) right bs)
          result ((fullAdder a b s.carry).1 :: S result)⟩ := by
  have hright' : Function.update S left as right = b :: bs := by
    rw [Function.update_of_ne hlr.symm, hright]
  have hresult' : Function.update (Function.update S left as) right bs result = S result := by
    rw [Function.update_of_ne hrres.symm, Function.update_of_ne hlres.symm]
  simp [addIteration, AddControl.setLeft, AddControl.setRight,
    AddControl.sumBit, AddControl.advance, hleft, hright', hresult']

/-! A concrete finite TM2 component and its whole-loop correctness theorem.
This component is later embedded into the RAM interpreter's larger control
graph. -/

inductive AddStack | left | right | result
  deriving DecidableEq, Fintype, Inhabited

inductive AddLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

def addMachine : Turing.FinTM2 where
  K := AddStack
  k₀ := .left
  k₁ := .result
  Γ _ := Bool
  Λ := AddLabel
  main := .loop
  σ := AddControl
  initialState := default
  m
    | .loop => addIteration .left .right .result .loop .done
    | .done => .halt

def addStackFamily (left right result : List Bool) : AddStack → List Bool
  | .left => left
  | .right => right
  | .result => result

def addCfg (carry : Bool) (left right result : List Bool) : addMachine.Cfg where
  l := some .loop
  var := ⟨carry, none, none⟩
  stk := addStackFamily left right result

def addDoneCfg (carry : Bool) (right result : List Bool) : addMachine.Cfg where
  l := some AddLabel.done
  var := ⟨carry, none, none⟩
  stk := addStackFamily [] right result

def addCarryOut : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, carry => (addCarryOut as bs (fullAdder a b carry).2)
  | _, _, carry => carry

@[simp] theorem addMachine_step_nil (carry : Bool) (right result : List Bool) :
    addMachine.step (addCfg carry [] right result) = some
      { l := some .done, var := ⟨carry, none, none⟩,
        stk := addStackFamily [] right result } := by
  change some (TM2.stepAux
      (addIteration AddStack.left AddStack.right AddStack.result AddLabel.loop AddLabel.done)
      ⟨carry, none, none⟩ (addStackFamily [] right result)) = _
  rw [stepAux_addIteration_nil]
  · rfl

@[simp] theorem addMachine_step_cons (carry a b : Bool)
    (as bs result : List Bool) :
    addMachine.step (addCfg carry (a :: as) (b :: bs) result) =
      some (addCfg (fullAdder a b carry).2 as bs
        ((fullAdder a b carry).1 :: result)) := by
  change some (TM2.stepAux
      (addIteration AddStack.left AddStack.right AddStack.result AddLabel.loop AddLabel.done)
      ⟨carry, none, none⟩ (addStackFamily (a :: as) (b :: bs) result)) = _
  have h := stepAux_addIteration_cons
    (left := AddStack.left) (right := AddStack.right) (result := AddStack.result)
    (loop := AddLabel.loop) (done := AddLabel.done)
    (s := (⟨carry, none, none⟩ : AddControl))
    (S := addStackFamily (a :: as) (b :: bs) result)
    (a := a) (b := b) (as := as) (bs := bs) rfl rfl
    (by decide) (by decide) (by decide)
  rw [h]
  congr 2
  funext k
  cases k <;> rfl

theorem addMachine_iterate (carry : Bool) (as bs result : List Bool)
    (hlen : as.length = bs.length) :
    ((fun o : Option addMachine.Cfg => o.bind addMachine.step)^[as.length])
        (some (addCfg carry as bs result)) =
      some (addCfg (addCarryOut as bs carry) [] []
        ((addBits as bs carry).reverse ++ result)) := by
  induction as generalizing bs carry result with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
        simp at hlen
        rw [List.length_cons, Function.iterate_succ_apply]
        simp only [Option.bind_some, addMachine_step_cons]
        rw [ih (fullAdder a b carry).2 bs
          ((fullAdder a b carry).1 :: result) hlen]
        simp [addBits, addCarryOut, List.reverse_cons, List.append_assoc]

theorem addMachine_reaches_done (carry : Bool) (as bs result : List Bool)
    (hlen : as.length = bs.length) :
    ((fun o : Option addMachine.Cfg => o.bind addMachine.step)^[as.length + 1])
        (some (addCfg carry as bs result)) =
      some (addDoneCfg (addCarryOut as bs carry) []
        ((addBits as bs carry).reverse ++ result)) := by
  rw [Nat.add_comm, Function.iterate_add_apply,
    addMachine_iterate carry as bs result hlen]
  simp only [Function.iterate_one, Option.bind_some]
  rw [addMachine_step_nil]
  rfl

/-! Stack reversal/move macro. -/

structure MoveControl where
  held : Option Bool
  deriving DecidableEq, Fintype, Inhabited

def moveIteration {K Λ : Type} [DecidableEq K]
    (source target : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ MoveControl :=
  .pop source (fun _ b => ⟨b⟩) <|
    .branch (fun s => s.held.isNone)
      (.goto fun _ => done)
      (.push target (fun s => s.held.getD false) <|
        .load (fun _ => ⟨none⟩) <|
          .goto fun _ => loop)

inductive MoveStack | source | target
  deriving DecidableEq, Fintype, Inhabited

inductive MoveLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

/-! Pointwise binary Boolean-operation macro (`and`, `or`, and `xor`). -/

structure ZipControl where
  left : Option Bool
  right : Option Bool
  deriving DecidableEq, Fintype, Inhabited

def zipIteration {K Λ : Type} [DecidableEq K] (f : Bool → Bool → Bool)
    (left right result : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ ZipControl :=
  .pop left (fun s a => { s with left := a }) <|
    .branch (fun s => s.left.isNone)
      (.goto fun _ => done)
      (.pop right (fun s b => { s with right := b }) <|
        .push result (fun s => f (s.left.getD false) (s.right.getD false)) <|
          .load (fun _ => ⟨none, none⟩) <|
            .goto fun _ => loop)

def zipMachine (f : Bool → Bool → Bool) : Turing.FinTM2 where
  K := AddStack
  k₀ := .left
  k₁ := .result
  Γ _ := Bool
  Λ := AddLabel
  main := .loop
  σ := ZipControl
  initialState := default
  m
    | .loop => zipIteration f .left .right .result .loop .done
    | .done => .halt

def zipCfg (f : Bool → Bool → Bool) (left right result : List Bool) :
    (zipMachine f).Cfg where
  l := some .loop
  var := ⟨none, none⟩
  stk := addStackFamily left right result

def zipPartialDoneCfg (f : Bool → Bool → Bool) (right result : List Bool) :
    (zipMachine f).Cfg where
  l := some .done
  var := ⟨none, none⟩
  stk := addStackFamily [] right result

def zipDoneCfg (f : Bool → Bool → Bool) (result : List Bool) :
    (zipMachine f).Cfg := zipPartialDoneCfg f [] result

@[simp] theorem zipMachine_step_nil (f : Bool → Bool → Bool)
    (right result : List Bool) :
    (zipMachine f).step (zipCfg f [] right result) =
      some (zipPartialDoneCfg f right result) := by
  change some (TM2.stepAux
    (zipIteration f AddStack.left AddStack.right AddStack.result AddLabel.loop AddLabel.done)
    ⟨none, none⟩ (addStackFamily [] right result)) = _
  simp [zipIteration, zipPartialDoneCfg, addStackFamily]

@[simp] theorem zipMachine_step_cons (f : Bool → Bool → Bool) (a b : Bool)
    (as bs result : List Bool) :
    (zipMachine f).step (zipCfg f (a :: as) (b :: bs) result) =
      some (zipCfg f as bs (f a b :: result)) := by
  change some (TM2.stepAux
    (zipIteration f AddStack.left AddStack.right AddStack.result AddLabel.loop AddLabel.done)
    ⟨none, none⟩ (addStackFamily (a :: as) (b :: bs) result)) = _
  simp [zipIteration, zipCfg, addStackFamily, Function.update]
  congr 2
  funext k
  cases k <;> rfl

theorem zipMachine_iterate (f : Bool → Bool → Bool) (as bs result : List Bool)
    (hlen : as.length = bs.length) :
    ((fun o : Option (zipMachine f).Cfg => o.bind (zipMachine f).step)^[as.length])
      (some (zipCfg f as bs result)) =
      some (zipCfg f [] [] ((zipBits f as bs).reverse ++ result)) := by
  induction as generalizing bs result with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
        simp at hlen
        rw [List.length_cons, Function.iterate_succ_apply]
        simp only [Option.bind_some, zipMachine_step_cons]
        rw [ih bs (f a b :: result) hlen]
        simp [zipBits, List.reverse_cons, List.append_assoc]

theorem zipMachine_reaches_done (f : Bool → Bool → Bool)
    (as bs result : List Bool) (hlen : as.length = bs.length) :
    ((fun o : Option (zipMachine f).Cfg => o.bind (zipMachine f).step)^[as.length + 1])
      (some (zipCfg f as bs result)) =
      some (zipDoneCfg f ((zipBits f as bs).reverse ++ result)) := by
  rw [Nat.add_comm, Function.iterate_add_apply,
    zipMachine_iterate f as bs result hlen]
  simp only [Function.iterate_one, Option.bind_some, zipMachine_step_nil]
  rfl

end Lax51Proofs.RamToTM
end

-- Module 284/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCompareMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure CompareControl where
  less : Bool
  left : Option Bool
  right : Option Bool
  deriving DecidableEq, Fintype, Inhabited

def CompareControl.advance (s : CompareControl) : CompareControl :=
  { less := if s.left = s.right then s.less
      else (!(s.left.getD false) && s.right.getD false),
    left := none, right := none }

inductive CompareStack | left | right | leftBackup | rightBackup
  deriving DecidableEq, Fintype, Inhabited

inductive CompareLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

end Lax51Proofs.RamToTM
end

-- Module 285/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSubtractMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure SubControl where
  borrow : Bool
  left : Option Bool
  right : Option Bool
  deriving DecidableEq, Fintype, Inhabited

def SubControl.differenceBit (s : SubControl) : Bool :=
  (fullSubtractor (s.left.getD false) (s.right.getD false) s.borrow).1

def SubControl.advance (s : SubControl) : SubControl :=
  { borrow := (fullSubtractor (s.left.getD false) (s.right.getD false) s.borrow).2,
    left := none, right := none }

def subIteration {K Λ : Type} [DecidableEq K]
    (left right result : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ SubControl :=
  .pop left (fun s a => { s with left := a }) <|
    .branch (fun s => s.left.isNone)
      (.goto fun _ => done)
      (.pop right (fun s b => { s with right := b }) <|
        .push result SubControl.differenceBit <|
          .load SubControl.advance <|
            .goto fun _ => loop)

def subMachine : Turing.FinTM2 where
  K := AddStack
  k₀ := .left
  k₁ := .result
  Γ _ := Bool
  Λ := AddLabel
  main := .loop
  σ := SubControl
  initialState := default
  m
    | .loop => subIteration .left .right .result .loop .done
    | .done => .halt

def subCfg (borrow : Bool) (left right result : List Bool) : subMachine.Cfg where
  l := some .loop
  var := ⟨borrow, none, none⟩
  stk := addStackFamily left right result

def subPartialDoneCfg (borrow : Bool) (right result : List Bool) : subMachine.Cfg where
  l := some .done
  var := ⟨borrow, none, none⟩
  stk := addStackFamily [] right result

def subDoneCfg (borrow : Bool) (result : List Bool) : subMachine.Cfg :=
  subPartialDoneCfg borrow [] result

@[simp] theorem subMachine_step_nil (borrow : Bool) (right result : List Bool) :
    subMachine.step (subCfg borrow [] right result) =
      some (subPartialDoneCfg borrow right result) := by
  change some (TM2.stepAux
    (subIteration AddStack.left AddStack.right AddStack.result AddLabel.loop AddLabel.done)
    ⟨borrow, none, none⟩ (addStackFamily [] right result)) = _
  simp [subIteration, subPartialDoneCfg, addStackFamily]

@[simp] theorem subMachine_step_cons (borrow a b : Bool)
    (as bs result : List Bool) :
    subMachine.step (subCfg borrow (a :: as) (b :: bs) result) =
      some (subCfg (fullSubtractor a b borrow).2 as bs
        ((fullSubtractor a b borrow).1 :: result)) := by
  change some (TM2.stepAux
    (subIteration AddStack.left AddStack.right AddStack.result AddLabel.loop AddLabel.done)
    ⟨borrow, none, none⟩ (addStackFamily (a :: as) (b :: bs) result)) = _
  simp [subIteration, SubControl.differenceBit, SubControl.advance,
    subCfg, addStackFamily, Function.update]
  congr 2
  funext k
  cases k <;> rfl

theorem subMachine_iterate (borrow : Bool) (as bs result : List Bool)
    (hlen : as.length = bs.length) :
    ((fun o : Option subMachine.Cfg => o.bind subMachine.step)^[as.length])
      (some (subCfg borrow as bs result)) =
      some (subCfg (subBorrowOut as bs borrow) [] []
        ((subBits as bs borrow).reverse ++ result)) := by
  induction as generalizing bs borrow result with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
        simp at hlen
        rw [List.length_cons, Function.iterate_succ_apply]
        simp only [Option.bind_some, subMachine_step_cons]
        rw [ih (fullSubtractor a b borrow).2 bs
          ((fullSubtractor a b borrow).1 :: result) hlen]
        simp [subBits, subBorrowOut, List.reverse_cons, List.append_assoc]

theorem subMachine_reaches_done (borrow : Bool) (as bs result : List Bool)
    (hlen : as.length = bs.length) :
    ((fun o : Option subMachine.Cfg => o.bind subMachine.step)^[as.length + 1])
      (some (subCfg borrow as bs result)) =
      some (subDoneCfg (subBorrowOut as bs borrow)
        ((subBits as bs borrow).reverse ++ result)) := by
  rw [Nat.add_comm, Function.iterate_add_apply,
    subMachine_iterate borrow as bs result hlen]
  simp only [Function.iterate_one, Option.bind_some, subMachine_step_nil]
  rfl

end Lax51Proofs.RamToTM
end

-- Module 286/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMShiftMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive ShiftStack | source | temp | result
  deriving DecidableEq, Fintype, Inhabited

inductive ShiftLabel | first | discard | second | prepend | done
  deriving DecidableEq, Fintype, Inhabited

def shiftMachine : Turing.FinTM2 where
  K := ShiftStack
  k₀ := .source
  k₁ := .result
  Γ _ := Bool
  Λ := ShiftLabel
  main := .first
  σ := MoveControl
  initialState := default
  m
    | .first => moveIteration .source .temp .first .discard
    | .discard => .pop .temp (fun _ _ => ⟨none⟩) (.goto fun _ => .second)
    | .second => moveIteration .temp .result .second .prepend
    | .prepend => .push .result (fun _ => false) (.goto fun _ => .done)
    | .done => .halt

def shiftStacks (source temp result : List Bool) : ShiftStack → List Bool
  | .source => source
  | .temp => temp
  | .result => result

def shiftCfg (l : ShiftLabel) (source temp result : List Bool) : shiftMachine.Cfg where
  l := some l
  var := ⟨none⟩
  stk := shiftStacks source temp result

@[simp] theorem shift_step_first_cons (a : Bool) (as temp result : List Bool) :
    shiftMachine.step (shiftCfg .first (a :: as) temp result) =
      some (shiftCfg .first as (a :: temp) result) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.source ShiftStack.temp ShiftLabel.first ShiftLabel.discard)
    ⟨none⟩ (shiftStacks (a :: as) temp result)) = _
  simp [moveIteration, shiftCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shift_step_first_nil (temp result : List Bool) :
    shiftMachine.step (shiftCfg .first [] temp result) =
      some (shiftCfg .discard [] temp result) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.source ShiftStack.temp ShiftLabel.first ShiftLabel.discard)
    ⟨none⟩ (shiftStacks [] temp result)) = _
  simp [moveIteration, shiftCfg, shiftStacks]

@[simp] theorem shift_step_discard (source result : List Bool) :
    shiftMachine.step (shiftCfg .discard source [] result) =
      some (shiftCfg .second source [] result) := by
  change some (TM2.stepAux
    (.pop ShiftStack.temp (fun _ _ => (⟨none⟩ : MoveControl))
      (.goto fun _ => ShiftLabel.second))
    ⟨none⟩ (shiftStacks source [] result)) = _
  simp [shiftCfg, shiftStacks]

@[simp] theorem shift_step_discard_cons (source result : List Bool) (a : Bool)
    (temp : List Bool) :
    shiftMachine.step (shiftCfg .discard source (a :: temp) result) =
      some (shiftCfg .second source temp result) := by
  change some (TM2.stepAux
    (.pop ShiftStack.temp (fun _ _ => (⟨none⟩ : MoveControl))
      (.goto fun _ => ShiftLabel.second))
    ⟨none⟩ (shiftStacks source (a :: temp) result)) = _
  simp [shiftCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shift_step_discard_any (source temp result : List Bool) :
    shiftMachine.step (shiftCfg .discard source temp result) =
      some (shiftCfg .second source temp.tail result) := by
  cases temp with
  | nil => exact shift_step_discard source result
  | cons a temp => exact shift_step_discard_cons source result a temp

@[simp] theorem shift_step_second_cons (source result : List Bool) (a : Bool)
    (temp : List Bool) :
    shiftMachine.step (shiftCfg .second source (a :: temp) result) =
      some (shiftCfg .second source temp (a :: result)) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.temp ShiftStack.result ShiftLabel.second ShiftLabel.prepend)
    ⟨none⟩ (shiftStacks source (a :: temp) result)) = _
  simp [moveIteration, shiftCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shift_step_second_nil (source result : List Bool) :
    shiftMachine.step (shiftCfg .second source [] result) =
      some (shiftCfg .prepend source [] result) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.temp ShiftStack.result ShiftLabel.second ShiftLabel.prepend)
    ⟨none⟩ (shiftStacks source [] result)) = _
  simp [moveIteration, shiftCfg, shiftStacks]

@[simp] theorem shift_step_prepend (source temp result : List Bool) :
    shiftMachine.step (shiftCfg .prepend source temp result) =
      some (shiftCfg .done source temp (false :: result)) := by
  change some (TM2.stepAux
    (.push ShiftStack.result (fun _ : MoveControl => false)
      (.goto fun _ => ShiftLabel.done))
    ⟨none⟩ (shiftStacks source temp result)) = _
  simp [shiftCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem shift_first_iterate (source temp result : List Bool) :
    ((fun o : Option shiftMachine.Cfg => o.bind shiftMachine.step)^[source.length])
      (some (shiftCfg .first source temp result)) =
      some (shiftCfg .first [] (source.reverse ++ temp) result) := by
  induction source generalizing temp with
  | nil => rfl
  | cons a as ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, shift_step_first_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem shift_second_iterate (source temp result : List Bool) :
    ((fun o : Option shiftMachine.Cfg => o.bind shiftMachine.step)^[temp.length])
      (some (shiftCfg .second source temp result)) =
      some (shiftCfg .second source [] (temp.reverse ++ result)) := by
  induction temp generalizing result with
  | nil => rfl
  | cons a temp ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, shift_step_second_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem shiftMachine_correct_nonempty (a : Bool) (as : List Bool) :
    ((fun o : Option shiftMachine.Cfg => o.bind shiftMachine.step)^[2 * (a :: as).length + 3])
      (some (shiftCfg .first (a :: as) [] [])) =
      some (shiftCfg .done [] [] (shiftLeftBits (a :: as))) := by
  let stepO := fun o : Option shiftMachine.Cfg => o.bind shiftMachine.step
  have chain {m n : ℕ} {x y z : Option shiftMachine.Cfg}
      (h₁ : (stepO^[m]) x = y) (h₂ : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hfirst := shift_first_iterate (a :: as) [] []
  have hsecond := shift_second_iterate ([] : List Bool) (a :: as).reverse.tail []
  simp only [List.append_nil] at hfirst hsecond
  have h₁ : (stepO^[1]) (some (shiftCfg .first [] (a :: as).reverse [])) =
      some (shiftCfg .discard [] (a :: as).reverse []) := by
    simpa [stepO] using shift_step_first_nil (a :: as).reverse ([] : List Bool)
  have h₂ : (stepO^[1]) (some (shiftCfg .discard [] (a :: as).reverse [])) =
      some (shiftCfg .second [] (a :: as).reverse.tail []) := by
    simpa [stepO] using shift_step_discard_any ([] : List Bool) (a :: as).reverse []
  have h₃ : (stepO^[1])
      (some (shiftCfg .second [] [] (a :: as).reverse.tail.reverse)) =
      some (shiftCfg .prepend [] [] (a :: as).reverse.tail.reverse) := by
    simpa [stepO] using
      shift_step_second_nil ([] : List Bool) (a :: as).reverse.tail.reverse
  have h₄ : (stepO^[1])
      (some (shiftCfg .prepend [] [] (a :: as).reverse.tail.reverse)) =
      some (shiftCfg .done [] [] (false :: (a :: as).reverse.tail.reverse)) := by
    simpa [stepO] using
      shift_step_prepend ([] : List Bool) ([] : List Bool) (a :: as).reverse.tail.reverse
  have h01 := chain hfirst h₁
  have h02 := chain h01 h₂
  have h03 := chain h02 hsecond
  have h04 := chain h03 h₃
  have h05 := chain h04 h₄
  dsimp [stepO] at h05
  have hexp :
      1 + (1 + ((a :: as).reverse.tail.length + (1 + (1 + (as.length + 1))))) =
        2 * (a :: as).length + 3 := by simp; omega
  rw [hexp] at h05
  have hout : (a :: as).reverse.tail.reverse = (a :: as).take as.length := by
    rw [List.tail_reverse, List.reverse_reverse, List.dropLast_eq_take]
    simp
  rw [hout] at h05
  simpa [shiftLeftBits] using h05

end Lax51Proofs.RamToTM
end

-- Module 287/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseEncoding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

/-- Finite work alphabet for serialized word lists and sparse memory. -/
inductive SparseSymbol
  | bit (value : Bool)
  | wordEnd
  | cellEnd
  | memoryEnd
  | inputEnd
  | outputEnd
  deriving DecidableEq, Fintype, Inhabited

def encodeFixedWord (w n : ℕ) : List SparseSymbol :=
  (fixedBits w n).map SparseSymbol.bit ++ [.wordEnd]

@[simp] theorem encodeFixedWord_length (w n : ℕ) :
    (encodeFixedWord w n).length = w + 1 := by
  simp [encodeFixedWord]

def encodeWordList (w : ℕ) (xs : List ℕ) : List SparseSymbol :=
  xs.flatMap (encodeFixedWord w)

@[simp] theorem encodeWordList_length (w : ℕ) (xs : List ℕ) :
    (encodeWordList w xs).length = xs.length * (w + 1) := by
  induction xs with
  | nil => simp [encodeWordList]
  | cons x xs ih => simp [encodeWordList, ih, Nat.add_mul]; omega

def encodeSparseCell (w : ℕ) (cell : ℕ × ℕ) : List SparseSymbol :=
  encodeFixedWord w cell.1 ++ encodeFixedWord w cell.2 ++ [.cellEnd]

@[simp] theorem encodeSparseCell_length (w : ℕ) (cell : ℕ × ℕ) :
    (encodeSparseCell w cell).length = 2 * w + 3 := by
  simp [encodeSparseCell]
  omega

def encodeSparseMemory (w : ℕ) (m : SparseMemory) : List SparseSymbol :=
  m.flatMap (encodeSparseCell w)

@[simp] theorem encodeSparseMemory_length (w : ℕ) (m : SparseMemory) :
    (encodeSparseMemory w m).length = m.length * (2 * w + 3) := by
  induction m with
  | nil => simp [encodeSparseMemory]
  | cons cell m ih => simp [encodeSparseMemory, ih, Nat.add_mul]; omega

end Lax51Proofs.RamToTM
end

-- Module 288/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMWordOperations20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

/-! Semantic contracts shared by the arithmetic branches of the RAM
interpreter.  Each operation consumes and produces a little-endian word of
the same width; the later control machine only has to realize these list
transformations. -/

/-- Fixed-width right shift.  Dropped low bits are replaced by zeroes at the
most-significant end. -/
def shiftRightBits : List Bool → List Bool
  | [] => []
  | _ :: bits => bits ++ [false]

@[simp] theorem bitsValue_append_false (bits : List Bool) :
    bitsValue (bits ++ [false]) = bitsValue bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [bitsValue, ih]

@[simp] theorem shiftRightBits_length_of_ne_nil {bits : List Bool}
    (h : bits ≠ []) : (shiftRightBits bits).length = bits.length := by
  cases bits with
  | nil => contradiction
  | cons b bs => simp [shiftRightBits]

theorem shiftRightBits_fixed (w a : ℕ) (ha : a < 2 ^ w) :
    shiftRightBits (fixedBits w a) = fixedBits w (a / 2) := by
  cases w with
  | zero => simp [shiftRightBits, fixedBits]
  | succ w =>
      have hdiv : a / 2 < 2 ^ w := by
        rw [pow_succ'] at ha
        omega
      change fixedBits w (a / 2) ++ [false] = fixedBits (w + 1) (a / 2)
      rw [← fixedBits_bitsValue (fixedBits w (a / 2) ++ [false])]
      rw [bitsValue_append_false, bitsValue_fixedBits_of_lt hdiv]
      simp

theorem divisionScan_quotient_length (d : ℕ) (s : DivisionScan)
    (bits : List Bool) :
    (divisionScan d s bits).quotient.length = s.quotient.length + bits.length := by
  induction bits generalizing s with
  | nil => simp [divisionScan]
  | cons b bits ih =>
      simp only [divisionScan]
      rw [ih]
      simp [divisionScanStep]
      omega

end Lax51Proofs.RamToTM
end

-- Module 289/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseParsing20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

def SparseSymbol.bitValue : SparseSymbol → Bool
  | .bit b => b
  | _ => false

@[simp] theorem SparseSymbol.bitValue_bit (b : Bool) :
    (SparseSymbol.bit b).bitValue = b := rfl

def normalizeSparseMemory (w : ℕ) (m : SparseMemory) : SparseMemory :=
  m.map fun cell => (cell.1 % 2 ^ w, cell.2 % 2 ^ w)

@[simp] theorem drop_one_cons {α : Type} (a : α) (xs : List α) :
    (a :: xs).drop 1 = xs := rfl

def consumeMarker : List SparseSymbol → List SparseSymbol
  | [] => []
  | _ :: xs => xs

@[simp] theorem consumeMarker_cons (a : SparseSymbol) (xs : List SparseSymbol) :
    consumeMarker (a :: xs) = xs := rfl

end Lax51Proofs.RamToTM
end

-- Module 290/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMWordTransferMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure WordTransferControl where
  held : Option SparseSymbol
  deriving DecidableEq, Fintype, Inhabited

inductive WordTransferStack | source | bits | backup
  deriving DecidableEq, Fintype, Inhabited

inductive WordTransferLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

end Lax51Proofs.RamToTM
end

-- Module 291/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseInvariant20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51Proofs.Microcode

def SparseMemory.Normalized (w : ℕ) : SparseMemory → Prop
  | [] => True
  | (a, v) :: m => a < 2 ^ w ∧ v < 2 ^ w ∧ Normalized w m

@[simp] theorem SparseMemory.normalized_nil (w : ℕ) :
    SparseMemory.Normalized w [] := by simp [SparseMemory.Normalized]

theorem SparseMemory.write_normalized (w : ℕ) {m : SparseMemory}
    (hm : m.Normalized w) (a v : ℕ) :
    (m.write w a v).Normalized w := by
  exact ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), hm⟩

theorem SparseMemory.normalize_eq_self {w : ℕ} {m : SparseMemory}
    (hm : m.Normalized w) : normalizeSparseMemory w m = m := by
  induction m with
  | nil => rfl
  | cons cell m ih =>
      rcases cell with ⟨a, v⟩
      rcases hm with ⟨ha, hv, htail⟩
      change (a % 2 ^ w, v % 2 ^ w) :: normalizeSparseMemory w m = (a, v) :: m
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv, ih htail]

theorem sparseEffect_mem_normalized {w : ℕ} {i : Instr} {s s' : SparseState}
    (hm : s.mem.Normalized w) (h : sparseEffect w i s = some s') :
    s'.mem.Normalized w := by
  cases i <;> simp [sparseEffect] at h
  case read a =>
    cases hin : s.inp with
    | nil => simp [hin] at h
    | cons v inp =>
      simp [hin] at h
      subst s'
      exact SparseMemory.write_normalized w hm a v
  all_goals
    subst s'
    first
    | exact SparseMemory.write_normalized _ hm _ _
    | exact hm

theorem sparseStep_mem_normalized {w : ℕ} {p : Program} {s s' : SparseState}
    (hm : s.mem.Normalized w) (h : sparseStep w p s = some s') :
    s'.mem.Normalized w := by
  unfold sparseStep at h
  cases hi : p[s.pc]? with
  | none => simp [hi] at h
  | some i =>
      simp [hi] at h
      exact sparseEffect_mem_normalized hm h

theorem sparseRun_mem_normalized {w : ℕ} {p : Program} {t : ℕ}
    {s s' : SparseState} (hm : s.mem.Normalized w)
    (h : sparseRun w p t s = some s') : s'.mem.Normalized w := by
  induction t generalizing s with
  | zero =>
      simp [sparseRun] at h
      subst s'
      exact hm
  | succ t ih =>
      simp only [sparseRun] at h
      cases hs : sparseStep w p s with
      | none => simp [hs] at h
      | some s₁ =>
        simp [hs] at h
        exact ih (sparseStep_mem_normalized hm hs) h

theorem sparseRun_init_mem_normalized {w : ℕ} {p : Program} {x : List ℕ}
    {t : ℕ} {s : SparseState}
    (h : sparseRun w p t (sparseInitState x) = some s) :
    s.mem.Normalized w :=
  sparseRun_mem_normalized (SparseMemory.normalized_nil w) h

end Lax51Proofs.RamToTM
end

-- Module 292/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSymbolEqualMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def symbolsEqual : List SparseSymbol → List SparseSymbol → Bool → Bool
  | a :: as, b :: bs, equal => symbolsEqual as bs (equal && decide (a = b))
  | _, _, equal => equal

structure SymbolEqualControl where
  equal : Bool
  left : Option SparseSymbol
  right : Option SparseSymbol
  deriving DecidableEq, Fintype, Inhabited

inductive SymbolEqualStack | left | right | leftBackup | rightBackup
  deriving DecidableEq, Fintype, Inhabited

inductive SymbolEqualLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

def SymbolEqualControl.advance (s : SymbolEqualControl) : SymbolEqualControl :=
  { equal := s.equal && decide (s.left = s.right), left := none, right := none }

@[simp] theorem symbolsEqual_false (as bs : List SparseSymbol) :
    symbolsEqual as bs false = false := by
  induction as generalizing bs with
  | nil => simp [symbolsEqual]
  | cons a as ih =>
      cases bs <;> simp [symbolsEqual, ih]

theorem symbolsEqual_true_of_length (as bs : List SparseSymbol)
    (hlen : as.length = bs.length) : symbolsEqual as bs true = decide (as = bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [symbolsEqual]
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
        simp at hlen
        by_cases hab : a = b
        · subst b
          simp [symbolsEqual, ih bs hlen]
        · simp [symbolsEqual, hab]

end Lax51Proofs.RamToTM
end

-- Module 293/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseLookup20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

def SparseMemory.find? : SparseMemory → ℕ → Option ℕ
  | [], _ => none
  | (a, v) :: m, target =>
      if target = a then some v else SparseMemory.find? m target

@[simp] theorem SparseMemory.find?_getD (m : SparseMemory) (a : ℕ) :
    (SparseMemory.find? m a).getD 0 = m.read a := by
  induction m with
  | nil => rfl
  | cons cell m ih =>
      rcases cell with ⟨b, v⟩
      by_cases h : a = b <;> simp [SparseMemory.find?, SparseMemory.read, h, ih]

structure EncodedLookupResult where
  value : Option ℕ
  rest : List SparseSymbol

end Lax51Proofs.RamToTM
end

-- Module 294/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCellTransferMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive CellTransferStack | source | address | value | backup
  deriving DecidableEq, Fintype, Inhabited

inductive CellTransferLabel | address | value | cellEnd | done
  deriving DecidableEq, Fintype, Inhabited

end Lax51Proofs.RamToTM
end

-- Module 295/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSymbolMoveMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure SymbolMoveControl where
  held : Option SparseSymbol
  deriving DecidableEq, Fintype, Inhabited

def symbolMoveIteration {K Λ : Type} [DecidableEq K]
    (source target : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => SparseSymbol) Λ SymbolMoveControl :=
  .pop source (fun _ a => ⟨a⟩) <|
    .branch (fun s => s.held.isNone)
      (.goto fun _ => done)
      (.push target (fun s => s.held.getD (.bit false)) <|
        .load (fun _ => default) <| .goto fun _ => loop)

inductive SymbolMoveStack | source | target
  deriving DecidableEq, Fintype, Inhabited

inductive SymbolMoveLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

def symbolMoveMachine : Turing.FinTM2 where
  K := SymbolMoveStack
  k₀ := .source
  k₁ := .target
  Γ _ := SparseSymbol
  Λ := SymbolMoveLabel
  main := .loop
  σ := SymbolMoveControl
  initialState := default
  m
    | .loop => symbolMoveIteration .source .target .loop .done
    | .done => .halt

def symbolMoveStacks (source target : List SparseSymbol) :
    SymbolMoveStack → List SparseSymbol
  | .source => source
  | .target => target

def symbolMoveCfg (source target : List SparseSymbol) : symbolMoveMachine.Cfg where
  l := some .loop
  var := default
  stk := symbolMoveStacks source target

def symbolMoveCfgState (state : SymbolMoveControl)
    (source target : List SparseSymbol) : symbolMoveMachine.Cfg where
  l := some .loop
  var := state
  stk := symbolMoveStacks source target

def symbolMoveDoneCfg (target : List SparseSymbol) : symbolMoveMachine.Cfg where
  l := some .done
  var := default
  stk := symbolMoveStacks [] target

@[simp] theorem symbolMove_step_state_nil (state : SymbolMoveControl)
    (target : List SparseSymbol) :
    symbolMoveMachine.step (symbolMoveCfgState state [] target) =
      some (symbolMoveDoneCfg target) := by
  change some (TM2.stepAux
    (symbolMoveIteration SymbolMoveStack.source SymbolMoveStack.target
      SymbolMoveLabel.loop SymbolMoveLabel.done)
    state (symbolMoveStacks [] target)) = _
  simp [symbolMoveIteration, symbolMoveDoneCfg, symbolMoveCfgState,
    symbolMoveStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem symbolMove_step_state_cons (state : SymbolMoveControl)
    (a : SparseSymbol) (source target : List SparseSymbol) :
    symbolMoveMachine.step (symbolMoveCfgState state (a :: source) target) =
      some (symbolMoveCfg source (a :: target)) := by
  change some (TM2.stepAux
    (symbolMoveIteration SymbolMoveStack.source SymbolMoveStack.target
      SymbolMoveLabel.loop SymbolMoveLabel.done)
    state (symbolMoveStacks (a :: source) target)) = _
  simp [symbolMoveIteration, symbolMoveCfgState, symbolMoveCfg,
    symbolMoveStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem symbolMove_step_nil (target : List SparseSymbol) :
    symbolMoveMachine.step (symbolMoveCfg [] target) =
      some (symbolMoveDoneCfg target) := by
  change some (TM2.stepAux
    (symbolMoveIteration SymbolMoveStack.source SymbolMoveStack.target
      SymbolMoveLabel.loop SymbolMoveLabel.done)
    default (symbolMoveStacks [] target)) = _
  simp [symbolMoveIteration, symbolMoveDoneCfg, symbolMoveStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem symbolMove_step_cons (a : SparseSymbol)
    (source target : List SparseSymbol) :
    symbolMoveMachine.step (symbolMoveCfg (a :: source) target) =
      some (symbolMoveCfg source (a :: target)) := by
  change some (TM2.stepAux
    (symbolMoveIteration SymbolMoveStack.source SymbolMoveStack.target
      SymbolMoveLabel.loop SymbolMoveLabel.done)
    default (symbolMoveStacks (a :: source) target)) = _
  simp [symbolMoveIteration, symbolMoveCfg, symbolMoveStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem symbolMove_iterate (source target : List SparseSymbol) :
    ((fun o : Option symbolMoveMachine.Cfg => o.bind symbolMoveMachine.step)^[source.length])
        (some (symbolMoveCfg source target)) =
      some (symbolMoveCfg [] (source.reverse ++ target)) := by
  induction source generalizing target with
  | nil => rfl
  | cons a source ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, symbolMove_step_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem symbolMove_reaches_done (source target : List SparseSymbol) :
    ((fun o : Option symbolMoveMachine.Cfg => o.bind symbolMoveMachine.step)^[source.length + 1])
        (some (symbolMoveCfg source target)) =
      some (symbolMoveDoneCfg (source.reverse ++ target)) := by
  rw [Nat.add_comm, Function.iterate_add_apply, symbolMove_iterate]
  simp only [Function.iterate_one, Option.bind_some, symbolMove_step_nil]

theorem symbolMove_reaches_done_from (state : SymbolMoveControl)
    (source target : List SparseSymbol) :
    ((fun o : Option symbolMoveMachine.Cfg => o.bind symbolMoveMachine.step)^[
      source.length + 1])
      (some (symbolMoveCfgState state source target)) =
      some (symbolMoveDoneCfg (source.reverse ++ target)) := by
  cases source with
  | nil => simpa using symbolMove_step_state_nil state target
  | cons a source =>
      rw [List.length_cons,
        show source.length + 1 + 1 = (source.length + 1) + 1 by omega,
        Function.iterate_succ_apply]
      simp only [Option.bind_some, symbolMove_step_state_cons]
      simpa [List.reverse_cons, List.append_assoc] using
        symbolMove_reaches_done source (a :: target)

end Lax51Proofs.RamToTM
end

-- Module 296/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLookupCellMachine20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure LookupCellControl where
  held : Option SparseSymbol
  equal : Bool
  left : Option SparseSymbol
  right : Option SparseSymbol
  deriving DecidableEq, Fintype, Inhabited

inductive LookupCellStack
  | source | address | value | cellBackup | query | addressBackup | queryBackup
  deriving DecidableEq, Fintype, Inhabited

inductive LookupCellLabel | address | value | cellEnd | compare | done
  deriving DecidableEq, Fintype, Inhabited

def LookupCellControl.clearHeld (s : LookupCellControl) : LookupCellControl :=
  { s with held := none }

def LookupCellControl.compareAdvance (s : LookupCellControl) : LookupCellControl :=
  { held := none, equal := s.equal && decide (s.left = s.right),
    left := none, right := none }

def lookupCellWordIteration {K Λ : Type} [DecidableEq K]
    (source target backup : K) (loop next : Λ) :
    TM2.Stmt (fun _ : K => SparseSymbol) Λ LookupCellControl :=
  .pop source (fun s a => { s with held := a }) <|
    .branch (fun s => s.held = some .wordEnd)
      (.push backup (fun _ => .wordEnd) <|
        .load LookupCellControl.clearHeld <| .goto fun _ => next)
      (.push target (fun s => s.held.getD (.bit false)) <|
        .push backup (fun s => s.held.getD (.bit false)) <|
          .load LookupCellControl.clearHeld <| .goto fun _ => loop)

def lookupCellCompareIteration {K Λ : Type} [DecidableEq K]
    (left right leftBackup rightBackup : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => SparseSymbol) Λ LookupCellControl :=
  .pop left (fun s a => { s with left := a }) <|
    .branch (fun s => s.left.isNone)
      (.goto fun _ => done)
      (.pop right (fun s b => { s with right := b }) <|
        .push leftBackup (fun s => s.left.getD (.bit false)) <|
          .push rightBackup (fun s => s.right.getD (.bit false)) <|
            .load LookupCellControl.compareAdvance <| .goto fun _ => loop)

end Lax51Proofs.RamToTM
end

-- Module 297/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseRunBounds20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51Proofs.Microcode

theorem sparseEffect_out_length_le {w : ℕ} {i : Instr} {s s' : SparseState}
    (h : sparseEffect w i s = some s') : s'.out.length ≤ s.out.length + 1 := by
  cases i <;> simp [sparseEffect] at h
  case read a =>
    cases hin : s.inp with
    | nil => simp [hin] at h
    | cons v inp => simp [hin] at h; subst s'; simp
  all_goals subst s' <;> simp

theorem sparseStep_out_length_le {w : ℕ} {p : Program} {s s' : SparseState}
    (h : sparseStep w p s = some s') : s'.out.length ≤ s.out.length + 1 := by
  unfold sparseStep at h
  cases hi : p[s.pc]? with
  | none => simp [hi] at h
  | some i =>
      simp [hi] at h
      exact sparseEffect_out_length_le h

theorem sparseRun_out_length_le {w : ℕ} {p : Program} {t : ℕ}
    {s s' : SparseState} (h : sparseRun w p t s = some s') :
    s'.out.length ≤ s.out.length + t := by
  induction t generalizing s with
  | zero => simp [sparseRun] at h; subst s'; omega
  | succ t ih =>
      simp only [sparseRun] at h
      cases hs : sparseStep w p s with
      | none => simp [hs] at h
      | some s₁ =>
        simp [hs] at h
        have hstep := sparseStep_out_length_le hs
        have hrest := ih h
        omega

theorem sparseRun_init_out_length_le {w : ℕ} {p : Program} {x : List ℕ}
    {t : ℕ} {s : SparseState}
    (h : sparseRun w p t (sparseInitState x) = some s) :
    s.out.length ≤ t := by
  simpa [sparseInitState] using sparseRun_out_length_le h

end Lax51Proofs.RamToTM
end

-- Module 298/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLookupScanMachine20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive LookupScanStack
  | source | address | value | cellBackup | query | addressBackup | queryBackup
  | processed | trash
  deriving DecidableEq, Fintype, Inhabited

inductive LookupScanLabel
  | scan | address | value | cellEnd | compare | decide
  | restoreQuery | discardAddress | discardValue | preserveCell | moveCell
  | afterCleanup | afterMove
  | restoreFound | restoreMissing | found | missing
  deriving DecidableEq, Fintype, Inhabited

def lookupScanMoveIteration {K Λ : Type} [DecidableEq K]
    (source target : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => SparseSymbol) Λ LookupCellControl :=
  .pop source (fun s a => { s with held := a }) <|
    .branch (fun s => s.held.isNone)
      (.load LookupCellControl.clearHeld <| .goto fun _ => done)
      (.push target (fun s => s.held.getD (.bit false)) <|
        .load LookupCellControl.clearHeld <| .goto fun _ => loop)

def lookupScanDiscardIteration {K Λ : Type} [DecidableEq K]
    (source : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => SparseSymbol) Λ LookupCellControl :=
  .pop source (fun s a => { s with held := a }) <|
    .branch (fun s => s.held.isNone)
      (.load LookupCellControl.clearHeld <| .goto fun _ => done)
      (.load LookupCellControl.clearHeld <| .goto fun _ => loop)

def lookupScanMachine : Turing.FinTM2 where
  K := LookupScanStack
  k₀ := .source
  k₁ := .value
  Γ _ := SparseSymbol
  Λ := LookupScanLabel
  main := .scan
  σ := LookupCellControl
  initialState := ⟨none, true, none, none⟩
  m
    | .scan =>
        .peek .source (fun s a => { s with held := a }) <|
          .branch (fun s => s.held = some .memoryEnd)
            (.load LookupCellControl.clearHeld <| .goto fun _ => .restoreMissing)
            (.load (fun s => { (LookupCellControl.clearHeld s) with equal := true }) <|
              .goto fun _ => .address)
    | .address => lookupCellWordIteration .source .address .cellBackup .address .value
    | .value => lookupCellWordIteration .source .value .cellBackup .value .cellEnd
    | .cellEnd =>
        .pop .source (fun s a => { s with held := a }) <|
          .push .cellBackup (fun s => s.held.getD .cellEnd) <|
            .load LookupCellControl.clearHeld <| .goto fun _ => .compare
    | .compare => lookupCellCompareIteration .address .query
        .addressBackup .queryBackup .compare .decide
    | .decide => .branch LookupCellControl.equal
        (.goto fun _ => .restoreQuery) (.goto fun _ => .restoreQuery)
    | .restoreQuery => lookupScanMoveIteration .queryBackup .query
        .restoreQuery .discardAddress
    | .discardAddress => lookupScanDiscardIteration .addressBackup
        .discardAddress .afterCleanup
    | .afterCleanup => .branch LookupCellControl.equal
        (.goto fun _ => .preserveCell) (.goto fun _ => .discardValue)
    | .discardValue => lookupScanDiscardIteration .value .discardValue .preserveCell
    | .preserveCell => lookupScanMoveIteration .cellBackup .trash
        .preserveCell .moveCell
    | .moveCell => lookupScanMoveIteration .trash .processed .moveCell .afterMove
    | .afterMove => .branch LookupCellControl.equal
        (.goto fun _ => .restoreFound) (.goto fun _ => .scan)
    | .restoreFound => lookupScanMoveIteration .processed .source .restoreFound .found
    | .restoreMissing => lookupScanMoveIteration .processed .source .restoreMissing .missing
    | .found => .halt
    | .missing => .halt

def lookupScanStacks (source address value cellBackup query addressBackup queryBackup
    processed trash : List SparseSymbol) : LookupScanStack → List SparseSymbol
  | .source => source
  | .address => address
  | .value => value
  | .cellBackup => cellBackup
  | .query => query
  | .addressBackup => addressBackup
  | .queryBackup => queryBackup
  | .processed => processed
  | .trash => trash

def lookupScanCfg (label : LookupScanLabel) (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) : lookupScanMachine.Cfg where
  l := some label
  var := ⟨none, equal, none, none⟩
  stk := lookupScanStacks source address value cellBackup query addressBackup queryBackup
    processed trash

@[simp] theorem lookupScan_step_empty_memory (equal : Bool)
    (address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .scan equal [.memoryEnd] address value
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .restoreMissing equal [.memoryEnd] address value cellBackup
      query addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (.peek LookupScanStack.source
      (fun s a => { s with held := a }) <|
      .branch (fun s => s.held = some SparseSymbol.memoryEnd)
        (.load LookupCellControl.clearHeld <| .goto fun _ => LookupScanLabel.restoreMissing)
        (.load (fun s => { (LookupCellControl.clearHeld s) with equal := true }) <|
          .goto fun _ => LookupScanLabel.address))
    ⟨none, equal, none, none⟩
    (lookupScanStacks [.memoryEnd] address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [LookupCellControl.clearHeld, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

theorem lookupScan_step_cell_start (equal : Bool) (a : SparseSymbol)
    (ha : a ≠ .memoryEnd)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .scan equal (a :: source) address value
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .address true (a :: source) address value cellBackup query
      addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (.peek LookupScanStack.source (fun s a => { s with held := a }) <|
      .branch (fun s => s.held = some SparseSymbol.memoryEnd)
        (.load LookupCellControl.clearHeld <| .goto fun _ => LookupScanLabel.restoreMissing)
        (.load (fun s => { (LookupCellControl.clearHeld s) with equal := true }) <|
          .goto fun _ => LookupScanLabel.address))
    ⟨none, equal, none, none⟩
    (lookupScanStacks (a :: source) address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [ha, LookupCellControl.clearHeld, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

theorem lookupScan_step_encoded_cell (equal : Bool) (w a v : ℕ)
    (suffix address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .scan equal
      (encodeSparseCell w (a, v) ++ suffix) address value cellBackup query addressBackup
      queryBackup processed trash) =
    some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix) address
      value cellBackup query addressBackup queryBackup processed trash) := by
  cases w with
  | zero =>
      simpa [encodeSparseCell, encodeFixedWord, fixedBits] using
        lookupScan_step_cell_start equal SparseSymbol.wordEnd (by simp)
          (encodeFixedWord 0 v ++ .cellEnd :: suffix) address value cellBackup query
          addressBackup queryBackup processed trash
  | succ w =>
      simpa [encodeSparseCell, encodeFixedWord, fixedBits] using
        lookupScan_step_cell_start equal (.bit a.bodd) (by simp)
          ((fixedBits w a.div2).map SparseSymbol.bit ++ .wordEnd ::
            (encodeFixedWord (w + 1) v ++ .cellEnd :: suffix))
          address value cellBackup query addressBackup queryBackup processed trash

@[simp] theorem lookupScan_step_address_bit (equal : Bool) (b : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .address equal (.bit b :: source) address
      value cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .address equal source (.bit b :: address) value
      (.bit b :: cellBackup) query addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupCellWordIteration LookupScanStack.source LookupScanStack.address
      LookupScanStack.cellBackup LookupScanLabel.address LookupScanLabel.value)
    ⟨none, equal, none, none⟩
    (lookupScanStacks (.bit b :: source) address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [lookupCellWordIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_address_end (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .address equal (.wordEnd :: source) address
      value cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .value equal source address value (.wordEnd :: cellBackup)
      query addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupCellWordIteration LookupScanStack.source LookupScanStack.address
      LookupScanStack.cellBackup LookupScanLabel.address LookupScanLabel.value)
    ⟨none, equal, none, none⟩
    (lookupScanStacks (.wordEnd :: source) address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [lookupCellWordIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_value_bit (equal : Bool) (b : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .value equal (.bit b :: source) address
      value cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .value equal source address (.bit b :: value)
      (.bit b :: cellBackup) query addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupCellWordIteration LookupScanStack.source LookupScanStack.value
      LookupScanStack.cellBackup LookupScanLabel.value LookupScanLabel.cellEnd)
    ⟨none, equal, none, none⟩
    (lookupScanStacks (.bit b :: source) address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [lookupCellWordIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_value_end (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .value equal (.wordEnd :: source) address
      value cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .cellEnd equal source address value (.wordEnd :: cellBackup)
      query addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupCellWordIteration LookupScanStack.source LookupScanStack.value
      LookupScanStack.cellBackup LookupScanLabel.value LookupScanLabel.cellEnd)
    ⟨none, equal, none, none⟩
    (lookupScanStacks (.wordEnd :: source) address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [lookupCellWordIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_cellEnd (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .cellEnd equal (.cellEnd :: source) address
      value cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .compare equal source address value (.cellEnd :: cellBackup)
      query addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (.pop LookupScanStack.source (fun s a => { s with held := a }) <|
      .push LookupScanStack.cellBackup (fun s => s.held.getD .cellEnd) <|
        .load LookupCellControl.clearHeld <| .goto fun _ => LookupScanLabel.compare)
    ⟨none, equal, none, none⟩
    (lookupScanStacks (.cellEnd :: source) address value cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [LookupCellControl.clearHeld, lookupScanCfg, lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_compare_cons (equal : Bool) (a b : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .compare equal source (a :: address) value
      cellBackup (b :: query) addressBackup queryBackup processed trash) =
    some (lookupScanCfg .compare (equal && decide (a = b)) source address value
      cellBackup query (a :: addressBackup) (b :: queryBackup) processed trash) := by
  change some (TM2.stepAux
    (lookupCellCompareIteration LookupScanStack.address LookupScanStack.query
      LookupScanStack.addressBackup LookupScanStack.queryBackup LookupScanLabel.compare
      LookupScanLabel.decide)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source (a :: address) value cellBackup (b :: query)
      addressBackup queryBackup processed trash)) = _
  simp [lookupCellCompareIteration, LookupCellControl.compareAdvance, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_compare_nil (equal : Bool)
    (source value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .compare equal source [] value cellBackup
      query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .decide equal source [] value cellBackup query addressBackup
      queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupCellCompareIteration LookupScanStack.address LookupScanStack.query
      LookupScanStack.addressBackup LookupScanStack.queryBackup LookupScanLabel.compare
      LookupScanLabel.decide)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source [] value cellBackup query addressBackup queryBackup
      processed trash)) = _
  simp [lookupCellCompareIteration, lookupScanCfg, lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_address_iterate (equal : Bool) (xs : List Bool)
    (suffix address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[xs.length])
      (some (lookupScanCfg .address equal
        (xs.map SparseSymbol.bit ++ .wordEnd :: suffix) address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .address equal (.wordEnd :: suffix)
      (xs.reverse.map SparseSymbol.bit ++ address) value
      (xs.reverse.map SparseSymbol.bit ++ cellBackup) query addressBackup queryBackup
      processed trash) := by
  induction xs generalizing address cellBackup with
  | nil => rfl
  | cons b xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.map_cons, List.cons_append, Option.bind_some,
        lookupScan_step_address_bit]
      rw [ih]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

theorem lookupScan_value_iterate (equal : Bool) (xs : List Bool)
    (suffix address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[xs.length])
      (some (lookupScanCfg .value equal
        (xs.map SparseSymbol.bit ++ .wordEnd :: suffix) address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .value equal (.wordEnd :: suffix) address
      (xs.reverse.map SparseSymbol.bit ++ value)
      (xs.reverse.map SparseSymbol.bit ++ cellBackup) query addressBackup queryBackup
      processed trash) := by
  induction xs generalizing value cellBackup with
  | nil => rfl
  | cons b xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.map_cons, List.cons_append, Option.bind_some,
        lookupScan_step_value_bit]
      rw [ih]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

theorem lookupScan_compare_iterate (equal : Bool)
    (address query source value cellBackup addressBackup queryBackup processed trash :
      List SparseSymbol) (hlen : address.length = query.length) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      address.length])
      (some (lookupScanCfg .compare equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .compare (symbolsEqual address query equal) source [] value
      cellBackup [] (address.reverse ++ addressBackup) (query.reverse ++ queryBackup)
      processed trash) := by
  induction address generalizing query equal addressBackup queryBackup with
  | nil =>
      cases query with
      | nil => rfl
      | cons q query => simp at hlen
  | cons a address ih =>
      cases query with
      | nil => simp at hlen
      | cons b query =>
        simp at hlen
        rw [List.length_cons, Function.iterate_succ_apply]
        simp only [Option.bind_some, lookupScan_step_compare_cons]
        rw [ih (query := query) (equal := equal && decide (a = b))
          (addressBackup := a :: addressBackup)
          (queryBackup := b :: queryBackup) hlen]
        simp [symbolsEqual, List.reverse_cons, List.append_assoc]

theorem lookupScan_compare_reaches_decide (equal : Bool)
    (address query source value cellBackup addressBackup queryBackup processed trash :
      List SparseSymbol) (hlen : address.length = query.length) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      address.length + 1])
      (some (lookupScanCfg .compare equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .decide (symbolsEqual address query equal) source [] value
      cellBackup [] (address.reverse ++ addressBackup) (query.reverse ++ queryBackup)
      processed trash) := by
  rw [Nat.add_comm, Function.iterate_add_apply,
    lookupScan_compare_iterate equal address query source value cellBackup
      addressBackup queryBackup processed trash hlen]
  simp only [Function.iterate_one, Option.bind_some, lookupScan_step_compare_nil]

theorem lookupScan_parse_fixed (equal : Bool) (w a v : ℕ)
    (suffix query processed trash : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      2 * w + 3])
      (some (lookupScanCfg .address equal (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] query [] [] processed trash)) =
    some (lookupScanCfg .compare equal suffix
      ((fixedBits w a).reverse.map SparseSymbol.bit)
      ((fixedBits w v).reverse.map SparseSymbol.bit)
      (.cellEnd :: .wordEnd :: (fixedBits w v).reverse.map SparseSymbol.bit ++
        .wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit)
      query [] [] processed trash) := by
  let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
  have haRun := lookupScan_address_iterate equal (fixedBits w a)
    (encodeFixedWord w v ++ .cellEnd :: suffix) [] [] [] query [] [] processed trash
  have haEnd : (stepO^[1])
      (some (lookupScanCfg .address equal
        (.wordEnd :: (encodeFixedWord w v ++ .cellEnd :: suffix))
        ((fixedBits w a).reverse.map SparseSymbol.bit) []
        ((fixedBits w a).reverse.map SparseSymbol.bit) query [] [] processed trash)) =
      some (lookupScanCfg .value equal
        (encodeFixedWord w v ++ .cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit) []
        (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit) query [] []
        processed trash) := by
    simpa [stepO, List.map_reverse] using
      lookupScan_step_address_end equal
        (encodeFixedWord w v ++ .cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit) []
        ((fixedBits w a).reverse.map SparseSymbol.bit) query [] [] processed trash
  have hvRun := lookupScan_value_iterate equal (fixedBits w v) (.cellEnd :: suffix)
    ((fixedBits w a).reverse.map SparseSymbol.bit) []
    (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit) query [] [] processed trash
  have hvRun' : (stepO^[w])
      (some (lookupScanCfg .value equal
        (encodeFixedWord w v ++ .cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit) []
        (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit) query [] []
        processed trash)) =
      some (lookupScanCfg .value equal (.wordEnd :: .cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit)) query [] []
        processed trash) := by
    simpa [stepO, encodeFixedWord, List.append_assoc] using hvRun
  have hvEnd : (stepO^[1])
      (some (lookupScanCfg .value equal (.wordEnd :: .cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit)) query [] []
        processed trash)) =
      some (lookupScanCfg .cellEnd equal (.cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        (.wordEnd :: ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit))) query [] []
        processed trash) := by
    simpa [stepO, List.map_reverse] using
      lookupScan_step_value_end equal (.cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit)) query [] []
        processed trash
  have hcEnd : (stepO^[1])
      (some (lookupScanCfg .cellEnd equal (.cellEnd :: suffix)
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        (.wordEnd :: ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit))) query [] []
        processed trash)) =
      some (lookupScanCfg .compare equal suffix
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        (.cellEnd :: .wordEnd :: ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit))) query [] []
        processed trash) := by
    simpa [stepO, List.map_reverse] using
      lookupScan_step_cellEnd equal suffix
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit)
        (.wordEnd :: ((fixedBits w v).reverse.map SparseSymbol.bit ++
          (.wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit))) query [] []
        processed trash
  simp only [fixedBits_length, List.append_nil] at haRun hvRun
  have chain {m n : ℕ} {x y z : Option lookupScanMachine.Cfg}
      (h₁ : (stepO^[m]) x = y) (h₂ : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hrun := chain (chain (chain (chain haRun haEnd) hvRun') hvEnd) hcEnd
  have hexp : 1 + (1 + (w + (1 + w))) = 2 * w + 3 := by omega
  rw [hexp] at hrun
  simpa [stepO, encodeSparseCell, encodeFixedWord, List.append_assoc] using hrun

theorem lookupScan_fixed_reaches_decide (w a v query : ℕ)
    (ha : a < 2 ^ w) (hq : query < 2 ^ w)
    (suffix processed trash : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      3 * w + 4])
      (some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] []
        processed trash)) =
    some (lookupScanCfg .decide (decide (a = query)) suffix []
      ((fixedBits w v).reverse.map SparseSymbol.bit)
      (.cellEnd :: .wordEnd :: (fixedBits w v).reverse.map SparseSymbol.bit ++
        .wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit)
      [] ((fixedBits w a).map SparseSymbol.bit)
      ((fixedBits w query).map SparseSymbol.bit) processed trash) := by
  let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
  have hparse := lookupScan_parse_fixed true w a v suffix
    ((fixedBits w query).reverse.map SparseSymbol.bit) processed trash
  have hcompare := lookupScan_compare_reaches_decide true
    ((fixedBits w a).reverse.map SparseSymbol.bit)
    ((fixedBits w query).reverse.map SparseSymbol.bit) suffix
    ((fixedBits w v).reverse.map SparseSymbol.bit)
    (.cellEnd :: .wordEnd :: (fixedBits w v).reverse.map SparseSymbol.bit ++
      .wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit) [] [] processed trash
    (by simp)
  simp only [List.length_map, List.length_reverse, fixedBits_length] at hcompare
  have chain {m n : ℕ} {x y z : Option lookupScanMachine.Cfg}
      (h₁ : (stepO^[m]) x = y) (h₂ : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hrun := chain hparse hcompare
  have hexp : (w + 1) + (2 * w + 3) = 3 * w + 4 := by omega
  rw [hexp] at hrun
  change (stepO^[3 * w + 4])
      (some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] []
        processed trash)) = _
  rw [hrun, symbolsEqual_true_of_length _ _ (by simp)]
  have heq :
      decide ((fixedBits w a).reverse.map SparseSymbol.bit =
        (fixedBits w query).reverse.map SparseSymbol.bit) = decide (a = query) := by
    by_cases h : a = query
    · subst query
      simp
    · have hplain : ¬((fixedBits w a).map SparseSymbol.bit =
          (fixedBits w query).map SparseSymbol.bit) := by
        intro hm
        apply h
        have hv := congrArg (List.map SparseSymbol.bitValue) hm
        have hfun : SparseSymbol.bitValue ∘ SparseSymbol.bit = id := by
          funext bit
          cases bit <;> rfl
        have hbits : fixedBits w a = fixedBits w query := by
          simpa only [List.map_map, hfun, List.map_id] using hv
        have hvalues := congrArg bitsValue hbits
        simpa [bitsValue_fixedBits_of_lt ha, bitsValue_fixedBits_of_lt hq] using hvalues
      simp [h, hplain]
  rw [heq]
  simp

@[simp] theorem lookupScan_step_preserveCell_nil (equal : Bool)
    (source address value query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .preserveCell equal source address value []
      query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .moveCell equal source address value [] query addressBackup
      queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.cellBackup LookupScanStack.trash
      LookupScanLabel.preserveCell LookupScanLabel.moveCell)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value [] query addressBackup queryBackup processed
      trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_preserveCell_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .preserveCell equal source address value
      (a :: cellBackup) query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .preserveCell equal source address value cellBackup query
      addressBackup queryBackup processed (a :: trash)) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.cellBackup LookupScanStack.trash
      LookupScanLabel.preserveCell LookupScanLabel.moveCell)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value (a :: cellBackup) query addressBackup
      queryBackup processed trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_preserveCell_reaches_moveCell (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      cellBackup.length + 1])
      (some (lookupScanCfg .preserveCell equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .moveCell equal source address value [] query addressBackup
      queryBackup processed (cellBackup.reverse ++ trash)) := by
  induction cellBackup generalizing trash with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one,
        Option.bind_some, lookupScan_step_preserveCell_nil, List.reverse_nil,
        List.nil_append]
  | cons a cellBackup ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_preserveCell_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem lookupScan_step_moveCell_nil (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .moveCell equal source address value cellBackup
      query addressBackup queryBackup processed []) =
    some (lookupScanCfg .afterMove equal source address value cellBackup query
      addressBackup queryBackup processed []) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.trash LookupScanStack.processed
      LookupScanLabel.moveCell LookupScanLabel.afterMove)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup queryBackup
      processed [])) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_moveCell_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .moveCell equal source address value
      cellBackup query addressBackup queryBackup processed (a :: trash)) =
    some (lookupScanCfg .moveCell equal source address value cellBackup query
      addressBackup queryBackup (a :: processed) trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.trash LookupScanStack.processed
      LookupScanLabel.moveCell LookupScanLabel.afterMove)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup
      queryBackup processed (a :: trash))) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_moveCell_iterate (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      trash.length])
      (some (lookupScanCfg .moveCell equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .moveCell equal source address value cellBackup query addressBackup
      queryBackup (trash.reverse ++ processed) []) := by
  induction trash generalizing processed with
  | nil => rfl
  | cons a trash ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_moveCell_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem lookupScan_moveCell_reaches_afterMove (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      trash.length + 1])
      (some (lookupScanCfg .moveCell equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .afterMove equal source address value cellBackup query addressBackup
      queryBackup (trash.reverse ++ processed) []) := by
  rw [Nat.add_comm, Function.iterate_add_apply, lookupScan_moveCell_iterate]
  simp only [Function.iterate_one, Option.bind_some, lookupScan_step_moveCell_nil]

@[simp] theorem lookupScan_step_discardValue_nil (equal : Bool)
    (source address cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .discardValue equal source address []
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .preserveCell equal source address [] cellBackup query
      addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanDiscardIteration LookupScanStack.value LookupScanLabel.discardValue
      LookupScanLabel.preserveCell)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address [] cellBackup query addressBackup queryBackup
      processed trash)) = _
  simp [lookupScanDiscardIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_discardValue_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .discardValue equal source address
      (a :: value) cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .discardValue equal source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanDiscardIteration LookupScanStack.value LookupScanLabel.discardValue
      LookupScanLabel.preserveCell)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address (a :: value) cellBackup query addressBackup
      queryBackup processed trash)) = _
  simp [lookupScanDiscardIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_discardValue_reaches_preserveCell (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      value.length + 1])
      (some (lookupScanCfg .discardValue equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .preserveCell equal source address [] cellBackup query
      addressBackup queryBackup processed trash) := by
  induction value with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one,
        Option.bind_some, lookupScan_step_discardValue_nil]
  | cons a value ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_discardValue_cons]
      exact ih

@[simp] theorem lookupScan_step_decide (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .decide equal source address value cellBackup
      query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .restoreQuery equal source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  cases equal <;> simp [lookupScanMachine, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

@[simp] theorem lookupScan_step_restoreQuery_nil (equal : Bool)
    (source address value cellBackup query addressBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .restoreQuery equal source address value
      cellBackup query addressBackup [] processed trash) =
    some (lookupScanCfg .discardAddress equal source address value cellBackup query
      addressBackup [] processed trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.queryBackup LookupScanStack.query
      LookupScanLabel.restoreQuery LookupScanLabel.discardAddress)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup [] processed
      trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_restoreQuery_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .restoreQuery equal source address value
      cellBackup query addressBackup (a :: queryBackup) processed trash) =
    some (lookupScanCfg .restoreQuery equal source address value cellBackup
      (a :: query) addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.queryBackup LookupScanStack.query
      LookupScanLabel.restoreQuery LookupScanLabel.discardAddress)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup
      (a :: queryBackup) processed trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_restoreQuery_reaches_discardAddress (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      queryBackup.length + 1])
      (some (lookupScanCfg .restoreQuery equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .discardAddress equal source address value cellBackup
      (queryBackup.reverse ++ query) addressBackup [] processed trash) := by
  induction queryBackup generalizing query with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one,
        Option.bind_some, lookupScan_step_restoreQuery_nil, List.reverse_nil,
        List.nil_append]
  | cons a queryBackup ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_restoreQuery_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem lookupScan_step_discardAddress_nil (equal : Bool)
    (source address value cellBackup query queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .discardAddress equal source address value
      cellBackup query [] queryBackup processed trash) =
    some (lookupScanCfg .afterCleanup equal source address value cellBackup query []
      queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanDiscardIteration LookupScanStack.addressBackup
      LookupScanLabel.discardAddress LookupScanLabel.afterCleanup)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query [] queryBackup processed
      trash)) = _
  simp [lookupScanDiscardIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_discardAddress_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .discardAddress equal source address value
      cellBackup query (a :: addressBackup) queryBackup processed trash) =
    some (lookupScanCfg .discardAddress equal source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanDiscardIteration LookupScanStack.addressBackup
      LookupScanLabel.discardAddress LookupScanLabel.afterCleanup)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query (a :: addressBackup)
      queryBackup processed trash)) = _
  simp [lookupScanDiscardIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_discardAddress_reaches_afterCleanup (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      addressBackup.length + 1])
      (some (lookupScanCfg .discardAddress equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .afterCleanup equal source address value cellBackup query []
      queryBackup processed trash) := by
  induction addressBackup with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one,
        Option.bind_some, lookupScan_step_discardAddress_nil]
  | cons a addressBackup ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_discardAddress_cons]
      exact ih

@[simp] theorem lookupScan_step_afterCleanup_true
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .afterCleanup true source address value
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .preserveCell true source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  simp [lookupScanMachine, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

@[simp] theorem lookupScan_step_afterCleanup_false
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .afterCleanup false source address value
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .discardValue false source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  simp [lookupScanMachine, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

@[simp] theorem lookupScan_step_afterMove_true
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .afterMove true source address value
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .restoreFound true source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  simp [lookupScanMachine, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

@[simp] theorem lookupScan_step_afterMove_false
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .afterMove false source address value
      cellBackup query addressBackup queryBackup processed trash) =
    some (lookupScanCfg .scan false source address value cellBackup query
      addressBackup queryBackup processed trash) := by
  simp [lookupScanMachine, lookupScanCfg, lookupScanStacks]
  all_goals congr 2

@[simp] theorem lookupScan_step_restoreFound_nil (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .restoreFound equal source address value
      cellBackup query addressBackup queryBackup [] trash) =
    some (lookupScanCfg .found equal source address value cellBackup query
      addressBackup queryBackup [] trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.processed LookupScanStack.source
      LookupScanLabel.restoreFound LookupScanLabel.found)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup queryBackup []
      trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_restoreFound_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .restoreFound equal source address value
      cellBackup query addressBackup queryBackup (a :: processed) trash) =
    some (lookupScanCfg .restoreFound equal (a :: source) address value cellBackup query
      addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.processed LookupScanStack.source
      LookupScanLabel.restoreFound LookupScanLabel.found)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup queryBackup
      (a :: processed) trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_restoreFound_reaches_found (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      processed.length + 1])
      (some (lookupScanCfg .restoreFound equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .found equal (processed.reverse ++ source) address value
      cellBackup query addressBackup queryBackup [] trash) := by
  induction processed generalizing source with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one,
        Option.bind_some, lookupScan_step_restoreFound_nil, List.reverse_nil,
        List.nil_append]
  | cons a processed ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_restoreFound_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem lookupScan_step_restoreMissing_nil (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .restoreMissing equal source address value
      cellBackup query addressBackup queryBackup [] trash) =
    some (lookupScanCfg .missing equal source address value cellBackup query
      addressBackup queryBackup [] trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.processed LookupScanStack.source
      LookupScanLabel.restoreMissing LookupScanLabel.missing)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup queryBackup []
      trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem lookupScan_step_restoreMissing_cons (equal : Bool) (a : SparseSymbol)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    lookupScanMachine.step (lookupScanCfg .restoreMissing equal source address value
      cellBackup query addressBackup queryBackup (a :: processed) trash) =
    some (lookupScanCfg .restoreMissing equal (a :: source) address value cellBackup query
      addressBackup queryBackup processed trash) := by
  change some (TM2.stepAux
    (lookupScanMoveIteration LookupScanStack.processed LookupScanStack.source
      LookupScanLabel.restoreMissing LookupScanLabel.missing)
    ⟨none, equal, none, none⟩
    (lookupScanStacks source address value cellBackup query addressBackup queryBackup
      (a :: processed) trash)) = _
  simp [lookupScanMoveIteration, LookupCellControl.clearHeld, lookupScanCfg,
    lookupScanStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem lookupScan_restoreMissing_reaches_missing (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      processed.length + 1])
      (some (lookupScanCfg .restoreMissing equal source address value cellBackup query
        addressBackup queryBackup processed trash)) =
    some (lookupScanCfg .missing equal (processed.reverse ++ source) address value
      cellBackup query addressBackup queryBackup [] trash) := by
  induction processed generalizing source with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one,
        Option.bind_some, lookupScan_step_restoreMissing_nil, List.reverse_nil,
        List.nil_append]
  | cons a processed ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      simp only [Option.bind_some, lookupScan_step_restoreMissing_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem lookupScan_failed_cell (w a v query : ℕ)
    (ha : a < 2 ^ w) (hq : query < 2 ^ w) (hne : a ≠ query)
    (suffix processed : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      10 * w + 18])
      (some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .scan false suffix [] [] []
      ((fixedBits w query).reverse.map SparseSymbol.bit) [] []
      ((encodeSparseCell w (a, v)).reverse ++ processed) []) := by
  let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
  let backup : List SparseSymbol :=
    .cellEnd :: .wordEnd :: (fixedBits w v).reverse.map SparseSymbol.bit ++
      .wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit
  have hbackup : backup = (encodeSparseCell w (a, v)).reverse := by
    simp [backup, encodeSparseCell, encodeFixedWord, List.reverse_append,
      List.map_reverse, List.append_assoc]
  have h0 := lookupScan_fixed_reaches_decide w a v query ha hq suffix processed []
  simp only [hne, decide_false] at h0
  change (stepO^[3 * w + 4])
      (some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .decide false suffix []
      ((fixedBits w v).reverse.map SparseSymbol.bit) backup []
      ((fixedBits w a).map SparseSymbol.bit) ((fixedBits w query).map SparseSymbol.bit)
      processed []) at h0
  have oneStep {x y : lookupScanMachine.Cfg}
      (h : lookupScanMachine.step x = some y) :
      (stepO^[1]) (some x) = some y := by
    simpa [stepO] using h
  have h1 := lookupScan_step_decide false suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup []
    ((fixedBits w a).map SparseSymbol.bit) ((fixedBits w query).map SparseSymbol.bit)
    processed []
  have h1' := oneStep h1
  have h2 := lookupScan_restoreQuery_reaches_discardAddress false suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup []
    ((fixedBits w a).map SparseSymbol.bit) ((fixedBits w query).map SparseSymbol.bit)
    processed []
  have h2' := h2
  simp only [List.append_nil, List.map_reverse] at h2'
  have h3 := lookupScan_discardAddress_reaches_afterCleanup false suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup
    ((fixedBits w query).reverse.map SparseSymbol.bit)
    ((fixedBits w a).map SparseSymbol.bit) [] processed []
  have h4 := lookupScan_step_afterCleanup_false suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup
    ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
  have h4' := oneStep h4
  have h5 := lookupScan_discardValue_reaches_preserveCell false suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup
    ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
  have h6 := lookupScan_preserveCell_reaches_moveCell false suffix [] [] backup
    ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
  have h7 := lookupScan_moveCell_reaches_afterMove false suffix [] [] []
    ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed backup.reverse
  have h6' := h6
  simp only [List.append_nil] at h6'
  have h7' := h7
  simp only [List.reverse_reverse] at h7'
  have h8 := lookupScan_step_afterMove_false suffix [] [] []
    ((fixedBits w query).reverse.map SparseSymbol.bit) [] []
    (backup ++ processed) []
  have h8' := oneStep h8
  have chain {m n : ℕ} {x y z : Option lookupScanMachine.Cfg}
      (hm : (stepO^[m]) x = y) (hn : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, hm, hn]
  simp only [← List.map_reverse] at h0 h1' h2' h3 h4' h5 h6' h7' h8'
  have hrun := chain (chain (chain (chain (chain (chain (chain (chain h0 h1') h2') h3)
    h4') h5) h6') h7') h8'
  simp only [List.length_map, List.length_reverse, fixedBits_length] at hrun
  rw [hbackup] at hrun
  simp only [List.length_reverse, encodeSparseCell_length] at hrun
  have hexp : 1 + ((2 * w + 3 + 1) + ((2 * w + 3 + 1) +
      ((w + 1) + (1 + ((w + 1) + ((w + 1) + (1 + (3 * w + 4)))))))) =
      10 * w + 18 := by omega
  rw [hexp] at hrun
  simpa [stepO, List.map_reverse, List.append_assoc] using hrun

theorem lookupScan_matching_cell (w a v : ℕ) (ha : a < 2 ^ w)
    (suffix processed : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      11 * w + processed.length + 21])
      (some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .found true
      (processed.reverse ++ encodeSparseCell w (a, v) ++ suffix) []
      ((fixedBits w v).reverse.map SparseSymbol.bit) []
      ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] [] []) := by
  let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
  let backup : List SparseSymbol :=
    .cellEnd :: .wordEnd :: (fixedBits w v).reverse.map SparseSymbol.bit ++
      .wordEnd :: (fixedBits w a).reverse.map SparseSymbol.bit
  have hbackup : backup = (encodeSparseCell w (a, v)).reverse := by
    simp [backup, encodeSparseCell, encodeFixedWord, List.reverse_append,
      List.map_reverse, List.append_assoc]
  have h0 := lookupScan_fixed_reaches_decide w a v a ha ha suffix processed []
  simp only [decide_true] at h0
  change (stepO^[3 * w + 4])
      (some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
        [] [] [] ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .decide true suffix []
      ((fixedBits w v).reverse.map SparseSymbol.bit) backup []
      ((fixedBits w a).map SparseSymbol.bit) ((fixedBits w a).map SparseSymbol.bit)
      processed []) at h0
  have oneStep {x y : lookupScanMachine.Cfg}
      (h : lookupScanMachine.step x = some y) :
      (stepO^[1]) (some x) = some y := by
    simpa [stepO] using h
  have h1 := oneStep (lookupScan_step_decide true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup []
    ((fixedBits w a).map SparseSymbol.bit) ((fixedBits w a).map SparseSymbol.bit)
    processed [])
  have h2 := lookupScan_restoreQuery_reaches_discardAddress true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup []
    ((fixedBits w a).map SparseSymbol.bit) ((fixedBits w a).map SparseSymbol.bit)
    processed []
  have h2' := h2
  simp only [List.append_nil, List.map_reverse] at h2'
  have h3 := lookupScan_discardAddress_reaches_afterCleanup true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup
    ((fixedBits w a).reverse.map SparseSymbol.bit)
    ((fixedBits w a).map SparseSymbol.bit) [] processed []
  have h4 := oneStep (lookupScan_step_afterCleanup_true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup
    ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] processed [])
  have h5 := lookupScan_preserveCell_reaches_moveCell true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) backup
    ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] processed []
  have h5' := h5
  simp only [List.append_nil] at h5'
  have h6 := lookupScan_moveCell_reaches_afterMove true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) []
    ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] processed backup.reverse
  have h6' := h6
  simp only [List.reverse_reverse] at h6'
  have h7 := oneStep (lookupScan_step_afterMove_true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) []
    ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] (backup ++ processed) [])
  have h8 := lookupScan_restoreFound_reaches_found true suffix []
    ((fixedBits w v).reverse.map SparseSymbol.bit) []
    ((fixedBits w a).reverse.map SparseSymbol.bit) [] [] (backup ++ processed) []
  have chain {m n : ℕ} {x y z : Option lookupScanMachine.Cfg}
      (hm : (stepO^[m]) x = y) (hn : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, hm, hn]
  simp only [← List.map_reverse] at h0 h1 h2' h3 h4 h5' h6' h7 h8
  have hrun := chain (chain (chain (chain (chain (chain (chain (chain h0 h1) h2') h3)
    h4) h5') h6') h7) h8
  simp only [List.length_map, List.length_reverse, fixedBits_length,
    List.length_append] at hrun
  rw [hbackup] at hrun
  simp only [List.length_reverse, encodeSparseCell_length, List.reverse_append,
    List.reverse_reverse] at hrun
  have hexp : (2 * w + 3 + processed.length + 1) +
      (1 + (2 * w + 3 + 1 + (2 * w + 3 + 1 +
        (1 + (w + 1 + (w + 1 + (1 + (3 * w + 4)))))))) =
      11 * w + processed.length + 21 := by omega
  rw [hexp] at hrun
  simpa [stepO, List.map_reverse, List.append_assoc] using hrun

end Lax51Proofs.RamToTM
end

-- Module 299/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLookupScanCorrect20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-- A normalized prefix containing no requested address is skipped exactly,
leaving its reversed serialization on the processed stack. -/
theorem lookupScan_skip_missing_prefix (w query : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : SparseMemory.find? m query = none)
    (equal : Bool) (suffix processed : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      m.length * (10 * w + 19)])
      (some (lookupScanCfg .scan equal (encodeSparseMemory w m ++ suffix) [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .scan (equal && decide m.isEmpty) suffix [] [] []
      ((fixedBits w query).reverse.map SparseSymbol.bit) [] []
      ((encodeSparseMemory w m).reverse ++ processed) []) := by
  induction m generalizing equal processed with
  | nil => simp [encodeSparseMemory]
  | cons cell m ih =>
      rcases cell with ⟨a, v⟩
      rcases hm with ⟨ha, hv, hm⟩
      have hqa : query ≠ a := by
        intro h
        simp [SparseMemory.find?, h] at hmissing
      have hne : a ≠ query := Ne.symm hqa
      have htail : SparseMemory.find? m query = none := by
        simpa [SparseMemory.find?, hqa] using hmissing
      let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
      let rest := encodeSparseMemory w m ++ suffix
      have hscan := lookupScan_step_encoded_cell equal w a v rest [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
      have hscan' : (stepO^[1])
          (some (lookupScanCfg .scan equal (encodeSparseCell w (a, v) ++ rest)
            [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
          some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ rest)
            [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []) := by
        simpa [stepO] using hscan
      have hcell := lookupScan_failed_cell w a v query ha hq hne rest processed
      have htailRun := ih hm htail false
        ((encodeSparseCell w (a, v)).reverse ++ processed)
      have chain {r s : ℕ} {x y z : Option lookupScanMachine.Cfg}
          (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
          (stepO^[s + r]) x = z := by
        rw [Function.iterate_add_apply, hr, hs]
      have hrun := chain (chain hscan' hcell) htailRun
      have hexp : m.length * (10 * w + 19) + ((10 * w + 18) + 1) =
          (m.length + 1) * (10 * w + 19) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hexp] at hrun
      simpa [stepO, rest, encodeSparseMemory, List.reverse_append,
        List.append_assoc] using hrun

/-- After a nonmatching prefix, the first matching cell is returned and the
entire prefix-plus-cell serialization is restored in its original order. -/
theorem lookupScan_found_after_prefix (w query v : ℕ) (hq : query < 2 ^ w)
    (pref : SparseMemory) (hp : pref.Normalized w)
    (hmissing : SparseMemory.find? pref query = none)
    (suffix processed : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      pref.length * (12 * w + 22) + 11 * w + processed.length + 22])
      (some (lookupScanCfg .scan true
        (encodeSparseMemory w pref ++ encodeSparseCell w (query, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .found true
      (processed.reverse ++ encodeSparseMemory w pref ++
        encodeSparseCell w (query, v) ++ suffix)
      [] ((fixedBits w v).reverse.map SparseSymbol.bit) []
      ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] []) := by
  let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
  let rest := encodeSparseCell w (query, v) ++ suffix
  let processed' := (encodeSparseMemory w pref).reverse ++ processed
  let scanEqual := true && decide pref.isEmpty
  have hprefix := lookupScan_skip_missing_prefix w query hq pref hp hmissing true
    rest processed
  have hscan := lookupScan_step_encoded_cell scanEqual w query v suffix [] [] []
    ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed' []
  have hscan' : (stepO^[1])
      (some (lookupScanCfg .scan scanEqual (encodeSparseCell w (query, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed' [])) =
      some (lookupScanCfg .address true (encodeSparseCell w (query, v) ++ suffix)
        [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed' []) := by
    simpa [stepO] using hscan
  have hmatch := lookupScan_matching_cell w query v hq suffix processed'
  have chain {r s : ℕ} {x y z : Option lookupScanMachine.Cfg}
      (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
      (stepO^[s + r]) x = z := by
    rw [Function.iterate_add_apply, hr, hs]
  have hrun := chain (chain hprefix hscan') hmatch
  dsimp only [processed'] at hrun
  simp only [List.length_append, List.length_reverse,
    encodeSparseMemory_length] at hrun
  have hexp :
      (11 * w + (pref.length * (2 * w + 3) + processed.length) + 21) +
          (1 + pref.length * (10 * w + 19)) =
        pref.length * (12 * w + 22) + 11 * w + processed.length + 22 := by
    ring
  rw [hexp] at hrun
  simpa [stepO, rest, processed', List.reverse_append, List.reverse_reverse,
    List.append_assoc] using hrun

theorem SparseMemory.normalized_append_left {w : ℕ} (p s : SparseMemory)
    (h : SparseMemory.Normalized w (List.append p s)) : p.Normalized w := by
  induction p with
  | nil => exact SparseMemory.normalized_nil w
  | cons cell p ih =>
      rcases cell with ⟨a, v⟩
      rcases h with ⟨ha, hv, htail⟩
      exact ⟨ha, hv, ih htail⟩

theorem SparseMemory.find?_eq_some_decompose {m : SparseMemory} {query value : ℕ}
    (h : SparseMemory.find? m query = some value) :
    ∃ p s : SparseMemory,
      m = List.append p ((query, value) :: s) ∧
        SparseMemory.find? p query = none := by
  induction m with
  | nil => simp [SparseMemory.find?] at h
  | cons cell m ih =>
      rcases cell with ⟨a, v⟩
      by_cases hqa : query = a
      · subst a
        simp [SparseMemory.find?] at h
        subst v
        exact ⟨[], m, by simp, by simp [SparseMemory.find?]⟩
      · have htail : SparseMemory.find? m query = some value := by
          simpa [SparseMemory.find?, hqa] using h
        rcases ih htail with ⟨p, s, hm, hp⟩
        refine ⟨(a, v) :: p, s, ?_, ?_⟩
        · simp [hm]
        · simp [SparseMemory.find?, hqa, hp]

/-- Extensional successful lookup theorem with a bound depending only on the
whole sparse-memory length, rather than the unknown first-match position. -/
theorem lookupScan_found (w query value : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? query = some value) (processed : List SparseSymbol) :
    ∃ n ≤ m.length * (12 * w + 22) + 11 * w + processed.length + 22,
      ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[n])
        (some (lookupScanCfg .scan true
          (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
          ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
      some (lookupScanCfg .found true
        (processed.reverse ++ encodeSparseMemory w m ++ [.memoryEnd]) []
        ((fixedBits w value).reverse.map SparseSymbol.bit) []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] []) := by
  rcases SparseMemory.find?_eq_some_decompose hfind with ⟨p, s, rfl, hpfind⟩
  have hp : p.Normalized w :=
    SparseMemory.normalized_append_left p ((query, value) :: s) hm
  let n := p.length * (12 * w + 22) + 11 * w + processed.length + 22
  refine ⟨n, ?_, ?_⟩
  · dsimp [n]
    have hlen : p.length ≤ (List.append p ((query, value) :: s)).length := by simp
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) (11 * w))
      (processed.length + 22)
  · have hrun := lookupScan_found_after_prefix w query value hq p hp hpfind
      (encodeSparseMemory w s ++ [.memoryEnd]) processed
    simpa [n, encodeSparseMemory, List.append_assoc] using hrun

/-- If no encoded cell has the requested address, the concrete scanner restores
the complete memory tape and reaches its missing exit. -/
theorem lookupScan_all_missing (w query : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : SparseMemory.find? m query = none)
    (equal : Bool) (processed : List SparseSymbol) :
    ((fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step)^[
      m.length * (12 * w + 22) + processed.length + 2])
      (some (lookupScanCfg .scan equal
        (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
    some (lookupScanCfg .missing (equal && decide m.isEmpty)
      (processed.reverse ++ encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
      ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] []) := by
  induction m generalizing equal processed with
  | nil =>
      let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
      have h0 := lookupScan_step_empty_memory equal [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
      have h0' : (stepO^[1])
          (some (lookupScanCfg .scan equal [.memoryEnd] [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
          some (lookupScanCfg .restoreMissing equal [.memoryEnd] [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []) := by
        simpa [stepO] using h0
      have h1 := lookupScan_restoreMissing_reaches_missing equal [.memoryEnd] [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
      have chain {r s : ℕ} {x y z : Option lookupScanMachine.Cfg}
          (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
          (stepO^[s + r]) x = z := by
        rw [Function.iterate_add_apply, hr, hs]
      have hrun := chain h0' h1
      simpa [stepO, encodeSparseMemory, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hrun
  | cons cell m ih =>
      rcases cell with ⟨a, v⟩
      rcases hm with ⟨ha, hv, hm⟩
      have hqa : query ≠ a := by
        intro h
        simp [SparseMemory.find?, h] at hmissing
      have hne : a ≠ query := Ne.symm hqa
      have htail : SparseMemory.find? m query = none := by
        simpa [SparseMemory.find?, hqa] using hmissing
      let stepO := fun o : Option lookupScanMachine.Cfg => o.bind lookupScanMachine.step
      let suffix := encodeSparseMemory w m ++ [.memoryEnd]
      have hscan := lookupScan_step_encoded_cell equal w a v suffix [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []
      have hscan' : (stepO^[1])
          (some (lookupScanCfg .scan equal (encodeSparseCell w (a, v) ++ suffix)
            [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed [])) =
          some (lookupScanCfg .address true (encodeSparseCell w (a, v) ++ suffix)
            [] [] [] ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] processed []) := by
        simpa [stepO] using hscan
      have hcell := lookupScan_failed_cell w a v query ha hq hne suffix processed
      have htailRun := ih hm htail false
        ((encodeSparseCell w (a, v)).reverse ++ processed)
      have chain {r s : ℕ} {x y z : Option lookupScanMachine.Cfg}
          (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
          (stepO^[s + r]) x = z := by
        rw [Function.iterate_add_apply, hr, hs]
      have hrun := chain (chain hscan' hcell) htailRun
      simp only [List.length_append, List.length_reverse, encodeSparseCell_length] at hrun
      have hexp :
          (m.length * (12 * w + 22) + (2 * w + 3 + processed.length) + 2) +
              ((10 * w + 18) + 1) =
            (m.length + 1) * (12 * w + 22) + processed.length + 2 := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hexp] at hrun
      simpa [stepO, suffix, encodeSparseMemory, List.reverse_append,
        List.reverse_reverse, List.append_assoc] using hrun

end Lax51Proofs.RamToTM
end

-- Module 300/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMZeroWordMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure ZeroWordControl where
  held : Option SparseSymbol
  deriving DecidableEq, Fintype, Inhabited

inductive ZeroWordStack | query | backup | result
  deriving DecidableEq, Fintype, Inhabited

inductive ZeroWordLabel | fill | restore | done
  deriving DecidableEq, Fintype, Inhabited

def zeroWordMachine : Turing.FinTM2 where
  K := ZeroWordStack
  k₀ := .query
  k₁ := .result
  Γ _ := SparseSymbol
  Λ := ZeroWordLabel
  main := .fill
  σ := ZeroWordControl
  initialState := default
  m
    | .fill =>
        .pop .query (fun _ a => ⟨a⟩) <|
          .branch (fun s => s.held.isNone)
            (.load (fun _ => default) <| .goto fun _ => .restore)
            (.push .backup (fun s => s.held.getD (.bit false)) <|
              .push .result (fun _ => .bit false) <|
                .load (fun _ => default) <| .goto fun _ => .fill)
    | .restore =>
        .pop .backup (fun _ a => ⟨a⟩) <|
          .branch (fun s => s.held.isNone)
            (.load (fun _ => default) <| .goto fun _ => .done)
            (.push .query (fun s => s.held.getD (.bit false)) <|
              .load (fun _ => default) <| .goto fun _ => .restore)
    | .done => .halt

def zeroWordProgram : ZeroWordLabel →
    TM2.Stmt (fun _ : ZeroWordStack => SparseSymbol)
      ZeroWordLabel ZeroWordControl := zeroWordMachine.m

def zeroWordStacks (query backup result : List SparseSymbol) :
    ZeroWordStack → List SparseSymbol
  | .query => query
  | .backup => backup
  | .result => result

def zeroWordCfg (label : ZeroWordLabel) (query backup result : List SparseSymbol) :
    zeroWordMachine.Cfg where
  l := some label
  var := default
  stk := zeroWordStacks query backup result

def zeroWordCfgState (label : ZeroWordLabel) (state : ZeroWordControl)
    (query backup result : List SparseSymbol) :
    TM2.Cfg (fun _ : ZeroWordStack => SparseSymbol)
      ZeroWordLabel ZeroWordControl where
  l := some label
  var := state
  stk := zeroWordStacks query backup result

theorem zeroWord_first_step_independent (state : ZeroWordControl)
    (query backup result : List SparseSymbol) :
    TM2.step zeroWordProgram
        (zeroWordCfgState .fill state query backup result) =
      TM2.step zeroWordProgram (zeroWordCfg .fill query backup result) := by
  cases query with
  | nil =>
      simp [TM2.step, zeroWordProgram, zeroWordMachine, zeroWordCfgState,
        zeroWordCfg, zeroWordStacks]
  | cons a query =>
      simp [TM2.step, zeroWordProgram, zeroWordMachine, zeroWordCfgState,
        zeroWordCfg, zeroWordStacks]

@[simp] theorem zeroWord_step_fill_nil (backup result : List SparseSymbol) :
    zeroWordMachine.step (zeroWordCfg .fill [] backup result) =
      some (zeroWordCfg .restore [] backup result) := by
  simp [zeroWordMachine, zeroWordCfg, zeroWordStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem zeroWord_step_fill_cons (a : SparseSymbol)
    (query backup result : List SparseSymbol) :
    zeroWordMachine.step (zeroWordCfg .fill (a :: query) backup result) =
      some (zeroWordCfg .fill query (a :: backup) (.bit false :: result)) := by
  simp [zeroWordMachine, zeroWordCfg, zeroWordStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem zeroWord_step_restore_nil (query result : List SparseSymbol) :
    zeroWordMachine.step (zeroWordCfg .restore query [] result) =
      some (zeroWordCfg .done query [] result) := by
  simp [zeroWordMachine, zeroWordCfg, zeroWordStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem zeroWord_step_restore_cons (a : SparseSymbol)
    (query backup result : List SparseSymbol) :
    zeroWordMachine.step (zeroWordCfg .restore query (a :: backup) result) =
      some (zeroWordCfg .restore (a :: query) backup result) := by
  simp [zeroWordMachine, zeroWordCfg, zeroWordStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem replicate_append_same_cons (n : ℕ) (a : SparseSymbol)
    (result : List SparseSymbol) :
    List.replicate n a ++ a :: result = a :: (List.replicate n a ++ result) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem zeroWord_fill_iterate (query backup result : List SparseSymbol) :
    ((fun o : Option zeroWordMachine.Cfg => o.bind zeroWordMachine.step)^[query.length])
      (some (zeroWordCfg .fill query backup result)) =
    some (zeroWordCfg .fill [] (query.reverse ++ backup)
      (List.replicate query.length (.bit false) ++ result)) := by
  induction query generalizing backup result with
  | nil => rfl
  | cons a query ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, zeroWord_step_fill_cons]
      rw [ih]
      congr 2
      · simp [List.reverse_cons, List.append_assoc]
      · exact replicate_append_same_cons query.length (.bit false) result

theorem zeroWord_restore_iterate (query backup result : List SparseSymbol) :
    ((fun o : Option zeroWordMachine.Cfg => o.bind zeroWordMachine.step)^[backup.length])
      (some (zeroWordCfg .restore query backup result)) =
    some (zeroWordCfg .restore (backup.reverse ++ query) [] result) := by
  induction backup generalizing query with
  | nil => rfl
  | cons a backup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, zeroWord_step_restore_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem zeroWord_correct (query result : List SparseSymbol) :
    ((fun o : Option zeroWordMachine.Cfg => o.bind zeroWordMachine.step)^[
      2 * query.length + 2])
      (some (zeroWordCfg .fill query [] result)) =
    some (zeroWordCfg .done query []
      (List.replicate query.length (.bit false) ++ result)) := by
  let stepO := fun o : Option zeroWordMachine.Cfg => o.bind zeroWordMachine.step
  have hfill := zeroWord_fill_iterate query [] result
  have hfillEnd := zeroWord_step_fill_nil query.reverse
    (List.replicate query.length (.bit false) ++ result)
  have hfillEnd' : (stepO^[1])
      (some (zeroWordCfg .fill [] query.reverse
        (List.replicate query.length (.bit false) ++ result))) =
      some (zeroWordCfg .restore [] query.reverse
        (List.replicate query.length (.bit false) ++ result)) := by
    simpa [stepO] using hfillEnd
  have hrestore := zeroWord_restore_iterate [] query.reverse
    (List.replicate query.length (.bit false) ++ result)
  have hrestoreEnd := zeroWord_step_restore_nil query
    (List.replicate query.length (.bit false) ++ result)
  have hrestoreEnd' : (stepO^[1])
      (some (zeroWordCfg .restore query []
        (List.replicate query.length (.bit false) ++ result))) =
      some (zeroWordCfg .done query []
        (List.replicate query.length (.bit false) ++ result)) := by
    simpa [stepO] using hrestoreEnd
  have chain {r s : ℕ} {x y z : Option zeroWordMachine.Cfg}
      (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
      (stepO^[s + r]) x = z := by
    rw [Function.iterate_add_apply, hr, hs]
  have hrestore' := hrestore
  simp only [List.reverse_reverse, List.append_nil] at hrestore'
  have hfill' := hfill
  simp only [List.append_nil] at hfill'
  have hrun := chain (chain (chain hfill' hfillEnd') hrestore') hrestoreEnd'
  simp only [List.length_reverse] at hrun
  have hexp : 1 + (query.length + (1 + query.length)) = 2 * query.length + 2 := by
    omega
  rw [hexp] at hrun
  simpa [stepO] using hrun

theorem zeroWord_correct_from (state : ZeroWordControl)
    (query result : List SparseSymbol) :
    ((fun o : Option zeroWordMachine.Cfg => o.bind (TM2.step zeroWordProgram))^[
      2 * query.length + 2])
      (some (zeroWordCfgState .fill state query [] result)) =
    some (zeroWordCfg .done query []
      (List.replicate query.length (.bit false) ++ result)) := by
  rw [show 2 * query.length + 2 = (2 * query.length + 1) + 1 by omega,
    Function.iterate_succ_apply]
  simp only [Option.bind_some, zeroWord_first_step_independent]
  have h := zeroWord_correct query result
  rw [show 2 * query.length + 2 = (2 * query.length + 1) + 1 by omega,
    Function.iterate_succ_apply] at h
  exact h

def zeroWordTypedCfg (label : ZeroWordLabel)
    (query backup result : List SparseSymbol) :
    TM2.Cfg (fun _ : ZeroWordStack => SparseSymbol)
      ZeroWordLabel ZeroWordControl where
  l := some label
  var := default
  stk := zeroWordStacks query backup result

theorem zeroWordTyped_correct (query result : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : ZeroWordStack => SparseSymbol)
      ZeroWordLabel ZeroWordControl) => o.bind (TM2.step zeroWordProgram))^[
        2 * query.length + 2])
      (some (zeroWordTypedCfg .fill query [] result)) =
    some (zeroWordTypedCfg .done query []
      (List.replicate query.length (.bit false) ++ result)) := by
  simpa [zeroWordProgram, zeroWordTypedCfg, zeroWordCfg, zeroWordMachine, Turing.FinTM2.Cfg] using
    zeroWord_correct query result

end Lax51Proofs.RamToTM
end

-- Module 301/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLiteralWordMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure LiteralWordControl (n : ℕ) where
  held : Option SparseSymbol
  remaining : Fin (n + 1)
  deriving DecidableEq, Fintype

def LiteralWordControl.initial (n : ℕ) : LiteralWordControl n :=
  ⟨none, ⟨n, Nat.lt_succ_self n⟩⟩

def LiteralWordControl.advance {n : ℕ}
    (s : LiteralWordControl n) : LiteralWordControl n :=
  ⟨none, ⟨s.remaining.val.div2,
    lt_of_le_of_lt (Nat.div_le_self _ _) s.remaining.isLt⟩⟩

inductive LiteralWordStack | query | backup | result
  deriving DecidableEq, Fintype, Inhabited

inductive LiteralWordLabel | emit | restore | done
  deriving DecidableEq, Fintype, Inhabited

def literalWordStacks (query backup result : List SparseSymbol) :
    LiteralWordStack → List SparseSymbol
  | .query => query
  | .backup => backup
  | .result => result

/-- The finite-control residue left by literal generation records precisely
whether the program literal fitted in the dynamic word width. -/
theorem literalWord_remaining_eq_zero_iff (n w : ℕ) :
    n / 2 ^ w = 0 ↔ n < 2 ^ w := by
  exact Nat.div_eq_zero_iff_lt (by positivity)

end Lax51Proofs.RamToTM
end

-- Module 302/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMPrependCellMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A sparse write is represented by prepending a serialized cell.  The
address and value inputs are reversed fixed-width words, which is the common
orientation used by the lookup and arithmetic macros. -/

structure PrependCellControl where
  held : Option SparseSymbol
  deriving DecidableEq, Fintype, Inhabited

inductive PrependCellStack | address | value | memory
  deriving DecidableEq, Fintype, Inhabited

inductive PrependCellLabel
  | cellEnd | valueEnd | value | addressEnd | address | done
  deriving DecidableEq, Fintype, Inhabited

def prependCellMoveIteration {K Λ : Type} [DecidableEq K]
    (source target : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => SparseSymbol) Λ PrependCellControl :=
  .pop source (fun _ a => ⟨a⟩) <|
    .branch (fun s => s.held.isNone)
      (.goto fun _ => done)
      (.push target (fun s => s.held.getD (.bit false)) <|
        .load (fun _ => default) <| .goto fun _ => loop)

def prependCellMachine : Turing.FinTM2 where
  K := PrependCellStack
  k₀ := .address
  k₁ := .memory
  Γ _ := SparseSymbol
  Λ := PrependCellLabel
  main := .cellEnd
  σ := PrependCellControl
  initialState := default
  m
    | .cellEnd => .push .memory (fun _ => .cellEnd) <| .goto fun _ => .valueEnd
    | .valueEnd => .push .memory (fun _ => .wordEnd) <| .goto fun _ => .value
    | .value => prependCellMoveIteration .value .memory .value .addressEnd
    | .addressEnd => .push .memory (fun _ => .wordEnd) <| .goto fun _ => .address
    | .address => prependCellMoveIteration .address .memory .address .done
    | .done => .halt

def prependCellStacks (address value memory : List SparseSymbol) :
    PrependCellStack → List SparseSymbol
  | .address => address
  | .value => value
  | .memory => memory

def prependCellCfg (label : PrependCellLabel)
    (address value memory : List SparseSymbol) : prependCellMachine.Cfg where
  l := some label
  var := default
  stk := prependCellStacks address value memory

@[simp] theorem prependCell_step_cellEnd (address value memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .cellEnd address value memory) =
      some (prependCellCfg .valueEnd address value (.cellEnd :: memory)) := by
  simp [prependCellMachine, prependCellCfg, prependCellStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem prependCell_step_valueEnd (address value memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .valueEnd address value memory) =
      some (prependCellCfg .value address value (.wordEnd :: memory)) := by
  simp [prependCellMachine, prependCellCfg, prependCellStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem prependCell_step_value_cons (a : SparseSymbol)
    (address value memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .value address (a :: value) memory) =
      some (prependCellCfg .value address value (a :: memory)) := by
  simp [prependCellMachine, prependCellMoveIteration, prependCellCfg,
    prependCellStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem prependCell_step_value_nil (address memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .value address [] memory) =
      some (prependCellCfg .addressEnd address [] memory) := by
  simp [prependCellMachine, prependCellMoveIteration, prependCellCfg,
    prependCellStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem prependCell_step_addressEnd (address value memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .addressEnd address value memory) =
      some (prependCellCfg .address address value (.wordEnd :: memory)) := by
  simp [prependCellMachine, prependCellCfg, prependCellStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem prependCell_step_address_cons (a : SparseSymbol)
    (address value memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .address (a :: address) value memory) =
      some (prependCellCfg .address address value (a :: memory)) := by
  simp [prependCellMachine, prependCellMoveIteration, prependCellCfg,
    prependCellStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem prependCell_step_address_nil (value memory : List SparseSymbol) :
    prependCellMachine.step (prependCellCfg .address [] value memory) =
      some (prependCellCfg .done [] value memory) := by
  simp [prependCellMachine, prependCellMoveIteration, prependCellCfg,
    prependCellStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem prependCell_value_iterate (address value memory : List SparseSymbol) :
    ((fun o : Option prependCellMachine.Cfg => o.bind prependCellMachine.step)^[
      value.length])
      (some (prependCellCfg .value address value memory)) =
    some (prependCellCfg .value address [] (value.reverse ++ memory)) := by
  induction value generalizing memory with
  | nil => rfl
  | cons a value ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, prependCell_step_value_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem prependCell_address_iterate (address value memory : List SparseSymbol) :
    ((fun o : Option prependCellMachine.Cfg => o.bind prependCellMachine.step)^[
      address.length])
      (some (prependCellCfg .address address value memory)) =
    some (prependCellCfg .address [] value (address.reverse ++ memory)) := by
  induction address generalizing memory with
  | nil => rfl
  | cons a address ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, prependCell_step_address_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem prependCell_correct (address value memory : List SparseSymbol) :
    ((fun o : Option prependCellMachine.Cfg => o.bind prependCellMachine.step)^[
      address.length + value.length + 5])
      (some (prependCellCfg .cellEnd address value memory)) =
    some (prependCellCfg .done [] []
      (address.reverse ++
        (.wordEnd :: value.reverse ++ (.wordEnd :: .cellEnd :: memory)))) := by
  let stepO := fun o : Option prependCellMachine.Cfg => o.bind prependCellMachine.step
  have chain {r s : ℕ} {x y z : Option prependCellMachine.Cfg}
      (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
      (stepO^[s + r]) x = z := by
    rw [Function.iterate_add_apply, hr, hs]
  have h0 : (stepO^[1]) (some (prependCellCfg .cellEnd address value memory)) =
      some (prependCellCfg .valueEnd address value (.cellEnd :: memory)) := by
    simpa [stepO] using prependCell_step_cellEnd address value memory
  have h1 : (stepO^[1])
      (some (prependCellCfg .valueEnd address value (.cellEnd :: memory))) =
      some (prependCellCfg .value address value (.wordEnd :: .cellEnd :: memory)) := by
    simpa [stepO] using prependCell_step_valueEnd address value (.cellEnd :: memory)
  have h2 := prependCell_value_iterate address value (.wordEnd :: .cellEnd :: memory)
  have h3 : (stepO^[1])
      (some (prependCellCfg .value address []
        (value.reverse ++ .wordEnd :: .cellEnd :: memory))) =
      some (prependCellCfg .addressEnd address []
        (value.reverse ++ .wordEnd :: .cellEnd :: memory)) := by
    simpa [stepO] using prependCell_step_value_nil address
      (value.reverse ++ .wordEnd :: .cellEnd :: memory)
  have h4 : (stepO^[1])
      (some (prependCellCfg .addressEnd address []
        (value.reverse ++ .wordEnd :: .cellEnd :: memory))) =
      some (prependCellCfg .address address []
        (.wordEnd :: value.reverse ++ (.wordEnd :: .cellEnd :: memory))) := by
    simpa [stepO, List.append_assoc] using prependCell_step_addressEnd address []
      (value.reverse ++ .wordEnd :: .cellEnd :: memory)
  have h5 := prependCell_address_iterate address []
    (.wordEnd :: value.reverse ++ (.wordEnd :: .cellEnd :: memory))
  have h6 : (stepO^[1])
      (some (prependCellCfg .address [] []
        (address.reverse ++
          (.wordEnd :: value.reverse ++ (.wordEnd :: .cellEnd :: memory))))) =
      some (prependCellCfg .done [] []
        (address.reverse ++
          (.wordEnd :: value.reverse ++ (.wordEnd :: .cellEnd :: memory)))) := by
    simpa [stepO, List.append_assoc] using prependCell_step_address_nil []
      (address.reverse ++
        (.wordEnd :: value.reverse ++ (.wordEnd :: .cellEnd :: memory)))
  have hrun := chain (chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5) h6
  have hexp : 1 + (address.length + (1 + (1 + (value.length + (1 + 1))))) =
      address.length + value.length + 5 := by omega
  rw [hexp] at hrun
  simpa [stepO, List.append_assoc] using hrun

theorem prependCell_fixed_correct (w a v : ℕ) (memory : List SparseSymbol) :
    ((fun o : Option prependCellMachine.Cfg => o.bind prependCellMachine.step)^[
      2 * w + 5])
      (some (prependCellCfg .cellEnd
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit) memory)) =
    some (prependCellCfg .done [] [] (encodeSparseCell w (a, v) ++ memory)) := by
  have h := prependCell_correct
    ((fixedBits w a).reverse.map SparseSymbol.bit)
    ((fixedBits w v).reverse.map SparseSymbol.bit) memory
  simp only [List.length_map, List.length_reverse, fixedBits_length] at h
  have htime : w + w + 5 = 2 * w + 5 := by omega
  rw [htime] at h
  simpa [encodeSparseCell, encodeFixedWord, List.map_reverse,
    List.append_assoc] using h

end Lax51Proofs.RamToTM
end

-- Module 303/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMOperandSemantics20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51Proofs.Microcode

/-! Semantic interface used by the concrete operand evaluator.  It separates
the low word that is placed on a work stack from the raw operand value.  The
distinction matters only for program literals: RAM subtraction, division and
shifts deliberately observe an oversized literal before final word
normalization. -/

def operandWordValue (w : ℕ) (o : Op) (m : SparseMemory) : ℕ :=
  sparseValue w o m % 2 ^ w

theorem SparseMemory.read_lt_of_normalized {w : ℕ} {m : SparseMemory}
    (hm : m.Normalized w) (a : ℕ) : m.read a < 2 ^ w := by
  induction m with
  | nil => simp [SparseMemory.read]
  | cons cell m ih =>
      rcases cell with ⟨b, v⟩
      rcases hm with ⟨_, hv, hm⟩
      by_cases hab : a = b
      · simpa [SparseMemory.read, hab] using hv
      · simpa [SparseMemory.read, hab] using ih hm

@[simp] theorem operandWordValue_lit (w n : ℕ) (m : SparseMemory) :
    operandWordValue w (.lit n) m = n % 2 ^ w := rfl

@[simp] theorem operandWordValue_mem (w a : ℕ) (m : SparseMemory) :
    operandWordValue w (.mem a) m = m.read (a % 2 ^ w) % 2 ^ w := rfl

@[simp] theorem operandWordValue_ind (w a : ℕ) (m : SparseMemory) :
    operandWordValue w (.ind a) m =
      m.read (m.read (a % 2 ^ w) % 2 ^ w) % 2 ^ w := rfl

theorem sparseValue_mem_lt {w : ℕ} {m : SparseMemory}
    (hm : m.Normalized w) (a : ℕ) : sparseValue w (.mem a) m < 2 ^ w := by
  exact SparseMemory.read_lt_of_normalized hm _

theorem sparseValue_ind_lt {w : ℕ} {m : SparseMemory}
    (hm : m.Normalized w) (a : ℕ) : sparseValue w (.ind a) m < 2 ^ w := by
  exact SparseMemory.read_lt_of_normalized hm _

theorem operandWordValue_lt (w : ℕ) (o : Op) (m : SparseMemory) :
    operandWordValue w o m < 2 ^ w := by
  exact Nat.mod_lt _ (by positivity)

end Lax51Proofs.RamToTM
end

-- Module 304/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMStatementEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Exact embedding of a finite-stack TM statement into the left summands of
larger stack and label types.  Local control is paired with arbitrary ambient
control.  This is the composition lemma used to reuse the verified arithmetic
and memory macros inside the RAM interpreter. -/

theorem iterate_optionBind_none {α : Type} (f : α → Option α) (n : ℕ) :
    ((fun o : Option α => o.bind f)^[n]) none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih

end Lax51Proofs.RamToTM
end

-- Module 305/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMAlphabetEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Transport a TM2 statement across a split injection/retraction of its
alphabet.  Correct executions only see encoded symbols; the retraction makes
the transported statement total on arbitrary ambient configurations. -/

def mapAlphabetStmt {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α) :
    TM2.Stmt (fun _ : K => α) Λ σ → TM2.Stmt (fun _ : K => β) Λ σ
  | .push k f q => .push k (fun s => encode (f s))
      (mapAlphabetStmt encode decode q)
  | .peek k f q => .peek k (fun s a => f s (a.map decode))
      (mapAlphabetStmt encode decode q)
  | .pop k f q => .pop k (fun s a => f s (a.map decode))
      (mapAlphabetStmt encode decode q)
  | .load f q => .load f (mapAlphabetStmt encode decode q)
  | .branch f q₁ q₂ => .branch f
      (mapAlphabetStmt encode decode q₁) (mapAlphabetStmt encode decode q₂)
  | .goto f => .goto f
  | .halt => .halt

def mapAlphabetStacks {α β K : Type} (encode : α → β)
    (stk : K → List α) : K → List β :=
  fun k => (stk k).map encode

def mapAlphabetCfg {α β K Λ σ : Type} (encode : α → β)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) :
    TM2.Cfg (fun _ : K => β) Λ σ where
  l := c.l
  var := c.var
  stk := mapAlphabetStacks encode c.stk

theorem update_mapAlphabetStacks {α β K : Type} [DecidableEq K]
    (encode : α → β) (stk : K → List α) (k : K) (xs : List α) :
    Function.update (mapAlphabetStacks encode stk) k (xs.map encode) =
      mapAlphabetStacks encode (Function.update stk k xs) := by
  funext j
  by_cases h : j = k
  · subst j; simp [mapAlphabetStacks]
  · simp [mapAlphabetStacks, h]

theorem stepAux_mapAlphabetStmt {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α)
    (hleft : ∀ a, decode (encode a) = a)
    (q : TM2.Stmt (fun _ : K => α) Λ σ) (v : σ)
    (stk : K → List α) :
    TM2.stepAux (mapAlphabetStmt encode decode q) v
        (mapAlphabetStacks encode stk) =
      mapAlphabetCfg encode (TM2.stepAux q v stk) := by
  induction q generalizing v stk with
  | push k f q ih =>
      simp only [mapAlphabetStmt, TM2.stepAux]
      change TM2.stepAux (mapAlphabetStmt encode decode q) v
          (Function.update (mapAlphabetStacks encode stk) k
            ((f v :: stk k).map encode)) = _
      rw [update_mapAlphabetStacks]
      exact ih v (Function.update stk k (f v :: stk k))
  | peek k f q ih =>
      simp only [mapAlphabetStmt, TM2.stepAux, mapAlphabetStacks]
      rw [List.head?_map]
      simp only [Option.map_map]
      have hmap : (stk k).head?.map (decode ∘ encode) = (stk k).head? := by
        cases (stk k).head? <;> simp [hleft]
      rw [hmap]
      exact ih (f v (stk k).head?) stk
  | pop k f q ih =>
      simp only [mapAlphabetStmt, TM2.stepAux, mapAlphabetStacks]
      rw [List.head?_map]
      simp only [Option.map_map]
      have hmap : (stk k).head?.map (decode ∘ encode) = (stk k).head? := by
        cases (stk k).head? <;> simp [hleft]
      rw [hmap]
      rw [show ((stk k).map encode).tail = (stk k).tail.map encode by
        cases stk k <;> rfl]
      rw [update_mapAlphabetStacks]
      exact ih (f v (stk k).head?)
        (Function.update stk k (stk k).tail)
  | load f q ih =>
      simp only [mapAlphabetStmt, TM2.stepAux]
      exact ih (f v) stk
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [mapAlphabetStmt, TM2.stepAux]
      cases h : f v <;> simp
      · exact ih₂ v stk
      · exact ih₁ v stk
  | goto f => rfl
  | halt => rfl

def mapAlphabetProgram {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ) :
    Λ → TM2.Stmt (fun _ : K => β) Λ σ :=
  fun l => mapAlphabetStmt encode decode (program l)

theorem step_mapAlphabetProgram {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α)
    (hleft : ∀ a, decode (encode a) = a)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) :
    TM2.step (mapAlphabetProgram encode decode program) (mapAlphabetCfg encode c) =
      (TM2.step program c).map (mapAlphabetCfg encode) := by
  cases c with
  | mk label v stk =>
      cases label with
      | none => rfl
      | some label =>
          simp only [mapAlphabetCfg, TM2.step, mapAlphabetProgram, Option.map_some]
          rw [stepAux_mapAlphabetStmt encode decode hleft]
          rfl

theorem iterate_mapAlphabetProgram {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α)
    (hleft : ∀ a, decode (encode a) = a)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (n : ℕ) (c : TM2.Cfg (fun _ : K => α) Λ σ) :
    ((fun o => o.bind (TM2.step (mapAlphabetProgram encode decode program)))^[n])
        (some (mapAlphabetCfg encode c)) =
      (((fun o => o.bind (TM2.step program))^[n]) (some c)).map
        (mapAlphabetCfg encode) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [Option.bind_some, step_mapAlphabetProgram encode decode hleft]
      cases h : TM2.step program c with
      | none =>
          simp only [Option.map_none]
          rw [iterate_optionBind_none, iterate_optionBind_none]
          rfl
      | some c' =>
          simp only [Option.map_some, Option.bind_some]
          exact ih c'

theorem transport_iterate_mapAlphabetProgram {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α)
    (hleft : ∀ a, decode (encode a) = a)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    {n : ℕ} {c d : TM2.Cfg (fun _ : K => α) Λ σ}
    (h : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d) :
    ((fun o => o.bind (TM2.step (mapAlphabetProgram encode decode program)))^[n])
        (some (mapAlphabetCfg encode c)) =
      some (mapAlphabetCfg encode d) := by
  rw [iterate_mapAlphabetProgram encode decode hleft]
  simp [h]

def sparseBitEncode (b : Bool) : SparseSymbol := .bit b

def sparseBitDecode : SparseSymbol → Bool
  | .bit b => b
  | _ => false

@[simp] theorem sparseBitDecode_encode (b : Bool) :
    sparseBitDecode (sparseBitEncode b) = b := rfl

end Lax51Proofs.RamToTM
end

-- Module 306/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMultiplyMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A width-uniform schoolbook multiplier.  The outer loop consumes the
multiplier least-significant bit first.  A true bit performs one ripple add;
every round shifts the multiplicand left once. -/

structure MulControl where
  selected : Option Bool
  carry : Bool
  left : Option Bool
  right : Option Bool
  held : Option Bool
  deriving DecidableEq, Fintype, Inhabited

def MulControl.sumBit (s : MulControl) : Bool :=
  (fullAdder (s.left.getD false) (s.right.getD false) s.carry).1

def MulControl.addAdvance (s : MulControl) : MulControl :=
  { s with
    carry := (fullAdder (s.left.getD false) (s.right.getD false) s.carry).2,
    left := none, right := none }

def MulControl.clearHeld (s : MulControl) : MulControl := { s with held := none }

inductive MulStack
  | multiplier | multiplicand | accumulator | multiplicandBackup | sumReverse | shiftTemp
  deriving DecidableEq, Fintype, Inhabited

inductive MulLabel
  | outer | select | add | restoreMultiplicand | restoreSum
  | shiftFirst | shiftDiscard | shiftSecond | shiftPrepend | done
  deriving DecidableEq, Fintype, Inhabited

def mulMoveIteration {K Λ : Type} [DecidableEq K]
    (source target : K) (loop done : Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ MulControl :=
  .pop source (fun s a => { s with held := a }) <|
    .branch (fun s => s.held.isNone)
      (.load MulControl.clearHeld <| .goto fun _ => done)
      (.push target (fun s => s.held.getD false) <|
        .load MulControl.clearHeld <| .goto fun _ => loop)

def mulMachine : Turing.FinTM2 where
  K := MulStack
  k₀ := .multiplicand
  k₁ := .accumulator
  Γ _ := Bool
  Λ := MulLabel
  main := .outer
  σ := MulControl
  initialState := default
  m
    | .outer =>
        .pop .multiplier (fun s a => { s with selected := a }) <|
          .branch (fun s => s.selected.isNone)
            (.goto fun _ => .done) (.goto fun _ => .select)
    | .select => .branch (fun s => s.selected.getD false)
        (.load (fun s => { s with carry := false, left := none, right := none }) <|
          .goto fun _ => .add)
        (.goto fun _ => .shiftFirst)
    | .add =>
        .pop .multiplicand (fun s a => { s with left := a }) <|
          .branch (fun s => s.left.isNone)
            (.goto fun _ => .restoreMultiplicand)
            (.pop .accumulator (fun s b => { s with right := b }) <|
              .push .multiplicandBackup (fun s => s.left.getD false) <|
                .push .sumReverse MulControl.sumBit <|
                  .load MulControl.addAdvance <| .goto fun _ => .add)
    | .restoreMultiplicand => mulMoveIteration .multiplicandBackup .multiplicand
        .restoreMultiplicand .restoreSum
    | .restoreSum => mulMoveIteration .sumReverse .accumulator
        .restoreSum .shiftFirst
    | .shiftFirst => mulMoveIteration .multiplicand .shiftTemp
        .shiftFirst .shiftDiscard
    | .shiftDiscard =>
        .pop .shiftTemp (fun s _ => MulControl.clearHeld s) <|
          .goto fun _ => .shiftSecond
    | .shiftSecond => mulMoveIteration .shiftTemp .multiplicand
        .shiftSecond .shiftPrepend
    | .shiftPrepend => .push .multiplicand (fun _ => false) <|
        .load (fun _ => default) <| .goto fun _ => .outer
    | .done => .halt

def mulStacks (multiplier multiplicand accumulator multiplicandBackup sumReverse shiftTemp :
    List Bool) : MulStack → List Bool
  | .multiplier => multiplier
  | .multiplicand => multiplicand
  | .accumulator => accumulator
  | .multiplicandBackup => multiplicandBackup
  | .sumReverse => sumReverse
  | .shiftTemp => shiftTemp

def mulCfg (label : MulLabel) (selected carry : Bool)
    (multiplier multiplicand accumulator multiplicandBackup sumReverse shiftTemp :
      List Bool) : mulMachine.Cfg where
  l := some label
  var := ⟨some selected, carry, none, none, none⟩
  stk := mulStacks multiplier multiplicand accumulator multiplicandBackup sumReverse shiftTemp

def mulOuterCfg (multiplier multiplicand accumulator : List Bool) : mulMachine.Cfg where
  l := some .outer
  var := default
  stk := mulStacks multiplier multiplicand accumulator [] [] []

def mulDoneCfg (multiplicand accumulator : List Bool) : mulMachine.Cfg where
  l := some .done
  var := default
  stk := mulStacks [] multiplicand accumulator [] [] []

@[simp] theorem mul_step_outer_nil (multiplicand accumulator : List Bool) :
    mulMachine.step (mulOuterCfg [] multiplicand accumulator) =
      some (mulDoneCfg multiplicand accumulator) := by
  simp [mulMachine, mulOuterCfg, mulDoneCfg, mulStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_outer_cons (b : Bool)
    (bits multiplicand accumulator : List Bool) :
    mulMachine.step (mulOuterCfg (b :: bits) multiplicand accumulator) =
      some (mulCfg .select b false bits multiplicand accumulator [] [] []) := by
  have hdefault : (default : MulControl)=⟨none,false,none,none,none⟩ := rfl
  simp [mulMachine, mulOuterCfg, mulCfg, mulStacks, Function.update,hdefault]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_select_false (bits multiplicand accumulator : List Bool) :
    mulMachine.step
        (mulCfg .select false false bits multiplicand accumulator [] [] []) =
      some (mulCfg .shiftFirst false false bits multiplicand accumulator [] [] []) := by
  simp [mulMachine, mulCfg, mulStacks]
  all_goals rfl

@[simp] theorem mul_step_select_true (bits multiplicand accumulator : List Bool) :
    mulMachine.step
        (mulCfg .select true false bits multiplicand accumulator [] [] []) =
      some (mulCfg .add true false bits multiplicand accumulator [] [] []) := by
  simp [mulMachine, mulCfg, mulStacks]
  all_goals rfl

@[simp] theorem mul_step_add_cons (selected carry x a : Bool)
    (bits xs as backup result temp : List Bool) :
    mulMachine.step
        (mulCfg .add selected carry bits (x :: xs) (a :: as) backup result temp) =
      some (mulCfg .add selected (fullAdder x a carry).2 bits xs as
        (x :: backup) ((fullAdder x a carry).1 :: result) temp) := by
  simp [mulMachine, MulControl.sumBit, MulControl.addAdvance, mulCfg, mulStacks,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_add_nil (selected carry : Bool)
    (bits backup result temp : List Bool) :
    mulMachine.step
        (mulCfg .add selected carry bits [] [] backup result temp) =
      some (mulCfg .restoreMultiplicand selected carry bits [] [] backup result temp) := by
  simp [mulMachine, mulCfg, mulStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem mul_add_iterate (selected carry : Bool)
    (bits left right backup result temp : List Bool)
    (hlen : left.length = right.length) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[left.length])
      (some (mulCfg .add selected carry bits left right backup result temp)) =
    some (mulCfg .add selected (addCarryOut left right carry) bits [] []
      (left.reverse ++ backup) ((addBits left right carry).reverse ++ result) temp) := by
  induction left generalizing right carry backup result with
  | nil =>
      cases right with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases right with
      | nil => simp at hlen
      | cons a as =>
          simp at hlen
          rw [List.length_cons, Function.iterate_succ_apply]
          simp only [Option.bind_some, mul_step_add_cons]
          rw [ih (fullAdder x a carry).2 as (x :: backup)
            ((fullAdder x a carry).1 :: result) hlen]
          simp [addCarryOut, addBits, List.reverse_cons, List.append_assoc]

@[simp] theorem mul_step_restoreMultiplicand_cons (selected carry a : Bool)
    (bits source target accumulator result temp : List Bool) :
    mulMachine.step (mulCfg .restoreMultiplicand selected carry bits target accumulator
      (a :: source) result temp) =
    some (mulCfg .restoreMultiplicand selected carry bits (a :: target) accumulator
      source result temp) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_restoreMultiplicand_nil (selected carry : Bool)
    (bits target accumulator result temp : List Bool) :
    mulMachine.step (mulCfg .restoreMultiplicand selected carry bits target accumulator
      [] result temp) =
    some (mulCfg .restoreSum selected carry bits target accumulator [] result temp) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_restoreSum_cons (selected carry a : Bool)
    (bits multiplicand accumulator backup source temp : List Bool) :
    mulMachine.step (mulCfg .restoreSum selected carry bits multiplicand accumulator
      backup (a :: source) temp) =
    some (mulCfg .restoreSum selected carry bits multiplicand (a :: accumulator)
      backup source temp) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_restoreSum_nil (selected carry : Bool)
    (bits multiplicand accumulator backup temp : List Bool) :
    mulMachine.step (mulCfg .restoreSum selected carry bits multiplicand accumulator
      backup [] temp) =
    some (mulCfg .shiftFirst selected carry bits multiplicand accumulator
      backup [] temp) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_shiftFirst_cons (selected carry a : Bool)
    (bits source accumulator backup result temp : List Bool) :
    mulMachine.step (mulCfg .shiftFirst selected carry bits (a :: source) accumulator
      backup result temp) =
    some (mulCfg .shiftFirst selected carry bits source accumulator backup result
      (a :: temp)) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_shiftFirst_nil (selected carry : Bool)
    (bits accumulator backup result temp : List Bool) :
    mulMachine.step (mulCfg .shiftFirst selected carry bits [] accumulator
      backup result temp) =
    some (mulCfg .shiftDiscard selected carry bits [] accumulator backup result temp) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_shiftDiscard_cons (selected carry a : Bool)
    (bits accumulator backup result temp : List Bool) :
    mulMachine.step (mulCfg .shiftDiscard selected carry bits [] accumulator
      backup result (a :: temp)) =
    some (mulCfg .shiftSecond selected carry bits [] accumulator backup result temp) := by
  simp [mulMachine, MulControl.clearHeld, mulCfg, mulStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_shiftSecond_cons (selected carry a : Bool)
    (bits multiplicand accumulator backup result source : List Bool) :
    mulMachine.step (mulCfg .shiftSecond selected carry bits multiplicand accumulator
      backup result (a :: source)) =
    some (mulCfg .shiftSecond selected carry bits (a :: multiplicand) accumulator
      backup result source) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_shiftSecond_nil (selected carry : Bool)
    (bits multiplicand accumulator backup result : List Bool) :
    mulMachine.step (mulCfg .shiftSecond selected carry bits multiplicand accumulator
      backup result []) =
    some (mulCfg .shiftPrepend selected carry bits multiplicand accumulator
      backup result []) := by
  simp [mulMachine, mulMoveIteration, MulControl.clearHeld, mulCfg, mulStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem mul_step_shiftPrepend (selected carry : Bool)
    (bits multiplicand accumulator : List Bool) :
    mulMachine.step (mulCfg .shiftPrepend selected carry bits multiplicand accumulator
      [] [] []) =
    some (mulOuterCfg bits (false :: multiplicand) accumulator) := by
  simp [mulMachine, mulCfg, mulOuterCfg, mulStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem mul_restoreMultiplicand_iterate (selected carry : Bool)
    (bits source target accumulator result temp : List Bool) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[source.length])
      (some (mulCfg .restoreMultiplicand selected carry bits target accumulator
        source result temp)) =
    some (mulCfg .restoreMultiplicand selected carry bits
      (source.reverse ++ target) accumulator [] result temp) := by
  induction source generalizing target with
  | nil => rfl
  | cons a source ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, mul_step_restoreMultiplicand_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem mul_restoreSum_iterate (selected carry : Bool)
    (bits multiplicand accumulator backup source temp : List Bool) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[source.length])
      (some (mulCfg .restoreSum selected carry bits multiplicand accumulator
        backup source temp)) =
    some (mulCfg .restoreSum selected carry bits multiplicand
      (source.reverse ++ accumulator) backup [] temp) := by
  induction source generalizing accumulator with
  | nil => rfl
  | cons a source ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, mul_step_restoreSum_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem mul_shiftFirst_iterate (selected carry : Bool)
    (bits source accumulator backup result temp : List Bool) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[source.length])
      (some (mulCfg .shiftFirst selected carry bits source accumulator backup result temp)) =
    some (mulCfg .shiftFirst selected carry bits [] accumulator backup result
      (source.reverse ++ temp)) := by
  induction source generalizing temp with
  | nil => rfl
  | cons a source ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, mul_step_shiftFirst_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem mul_shiftSecond_iterate (selected carry : Bool)
    (bits multiplicand accumulator backup result source : List Bool) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[source.length])
      (some (mulCfg .shiftSecond selected carry bits multiplicand accumulator
        backup result source)) =
    some (mulCfg .shiftSecond selected carry bits (source.reverse ++ multiplicand)
      accumulator backup result []) := by
  induction source generalizing multiplicand with
  | nil => rfl
  | cons a source ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, mul_step_shiftSecond_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem mul_shift_phase (selected carry a : Bool) (as bits accumulator : List Bool) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[
      2 * (a :: as).length + 3])
      (some (mulCfg .shiftFirst selected carry bits (a :: as) accumulator [] [] [])) =
    some (mulOuterCfg bits (shiftLeftBits (a :: as)) accumulator) := by
  let stepO := fun o : Option mulMachine.Cfg => o.bind mulMachine.step
  have chain {r s : ℕ} {x y z : Option mulMachine.Cfg}
      (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
      (stepO^[s + r]) x = z := by
    rw [Function.iterate_add_apply, hr, hs]
  have hfirst := mul_shiftFirst_iterate selected carry bits (a :: as) accumulator [] [] []
  have hfirstEnd : (stepO^[1])
      (some (mulCfg .shiftFirst selected carry bits [] accumulator [] []
        (a :: as).reverse)) =
      some (mulCfg .shiftDiscard selected carry bits [] accumulator [] []
        (a :: as).reverse) := by
    simpa [stepO] using mul_step_shiftFirst_nil selected carry bits accumulator [] []
      (a :: as).reverse
  have hrev : (a :: as).reverse ≠ [] := by simp
  cases htemp : (a :: as).reverse with
  | nil => contradiction
  | cons top rest =>
      have hfirst' := hfirst
      simp only [List.append_nil] at hfirst'
      rw [htemp] at hfirst'
      have hfirstEnd' := hfirstEnd
      rw [htemp] at hfirstEnd'
      have hdiscard : (stepO^[1])
          (some (mulCfg .shiftDiscard selected carry bits [] accumulator [] []
            (top :: rest))) =
          some (mulCfg .shiftSecond selected carry bits [] accumulator [] [] rest) := by
        simpa [stepO] using mul_step_shiftDiscard_cons selected carry top bits accumulator [] [] rest
      have hsecond := mul_shiftSecond_iterate selected carry bits [] accumulator [] [] rest
      have hsecond' := hsecond
      simp only [List.append_nil] at hsecond'
      have hsecondEnd : (stepO^[1])
          (some (mulCfg .shiftSecond selected carry bits rest.reverse accumulator [] [] [])) =
          some (mulCfg .shiftPrepend selected carry bits rest.reverse accumulator [] [] []) := by
        simpa [stepO] using mul_step_shiftSecond_nil selected carry bits rest.reverse accumulator [] []
      have hprepend : (stepO^[1])
          (some (mulCfg .shiftPrepend selected carry bits rest.reverse accumulator [] [] [])) =
          some (mulOuterCfg bits (false :: rest.reverse) accumulator) := by
        simpa [stepO] using mul_step_shiftPrepend selected carry bits rest.reverse accumulator
      have hrun := chain (chain (chain (chain hfirst' hfirstEnd') hdiscard) hsecond')
        (chain hsecondEnd hprepend)
      have hrest : rest = (a :: as).reverse.tail := by simp [htemp]
      have hout : false :: rest.reverse = shiftLeftBits (a :: as) := by
        rw [hrest, List.tail_reverse, List.reverse_reverse, List.dropLast_eq_take]
        simp [shiftLeftBits]
      have hlen : rest.length + 1 = (a :: as).length := by
        rw [hrest]
        simp
      have hexp : 1 + 1 + (rest.length + (1 + (1 + (a :: as).length))) =
          2 * (a :: as).length + 3 := by omega
      rw [hexp] at hrun
      simpa [stepO, hout] using hrun

theorem mul_false_round (a : Bool) (as bits accumulator : List Bool) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[
      2 * (a :: as).length + 5])
      (some (mulOuterCfg (false :: bits) (a :: as) accumulator)) =
    some (mulOuterCfg bits (shiftLeftBits (a :: as)) accumulator) := by
  let stepO := fun o : Option mulMachine.Cfg => o.bind mulMachine.step
  have h0 : (stepO^[1])
      (some (mulOuterCfg (false :: bits) (a :: as) accumulator)) =
      some (mulCfg .select false false bits (a :: as) accumulator [] [] []) := by
    simpa [stepO] using mul_step_outer_cons false bits (a :: as) accumulator
  have h1 : (stepO^[1])
      (some (mulCfg .select false false bits (a :: as) accumulator [] [] [])) =
      some (mulCfg .shiftFirst false false bits (a :: as) accumulator [] [] []) := by
    simpa [stepO] using mul_step_select_false bits (a :: as) accumulator
  have hs := mul_shift_phase false false a as bits accumulator
  have chain {r s : ℕ} {x y z : Option mulMachine.Cfg}
      (hr : (stepO^[r]) x = y) (ht : (stepO^[s]) y = z) :
      (stepO^[s + r]) x = z := by rw [Function.iterate_add_apply, hr, ht]
  have hrun := chain (chain h0 h1) hs
  have hexp : (2 * (a :: as).length + 3) + (1 + 1) =
      2 * (a :: as).length + 5 := by omega
  rw [hexp] at hrun
  simpa [stepO] using hrun

theorem mul_true_round (a : Bool) (as bits accumulator : List Bool)
    (hlen : accumulator.length = (a :: as).length) :
    ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[
      5 * (a :: as).length + 8])
      (some (mulOuterCfg (true :: bits) (a :: as) accumulator)) =
    some (mulOuterCfg bits (shiftLeftBits (a :: as))
      (addBits (a :: as) accumulator false)) := by
  let x := a :: as
  let sum := addBits x accumulator false
  let carry := addCarryOut x accumulator false
  let stepO := fun o : Option mulMachine.Cfg => o.bind mulMachine.step
  have chain {r s : ℕ} {u v z : Option mulMachine.Cfg}
      (hr : (stepO^[r]) u = v) (ht : (stepO^[s]) v = z) :
      (stepO^[s + r]) u = z := by rw [Function.iterate_add_apply, hr, ht]
  have h0 : (stepO^[1]) (some (mulOuterCfg (true :: bits) x accumulator)) =
      some (mulCfg .select true false bits x accumulator [] [] []) := by
    simpa [stepO, x] using mul_step_outer_cons true bits x accumulator
  have h1 : (stepO^[1])
      (some (mulCfg .select true false bits x accumulator [] [] [])) =
      some (mulCfg .add true false bits x accumulator [] [] []) := by
    simpa [stepO] using mul_step_select_true bits x accumulator
  have hadd := mul_add_iterate true false bits x accumulator [] [] [] hlen.symm
  have hadd' := hadd
  simp only [List.append_nil] at hadd'
  have haddEnd : (stepO^[1])
      (some (mulCfg .add true carry bits [] [] x.reverse sum.reverse [])) =
      some (mulCfg .restoreMultiplicand true carry bits [] [] x.reverse sum.reverse []) := by
    simpa [stepO, carry, sum] using mul_step_add_nil true carry bits x.reverse sum.reverse []
  have hrestoreX := mul_restoreMultiplicand_iterate true carry bits x.reverse [] []
    sum.reverse []
  have hrestoreX' := hrestoreX
  simp only [List.reverse_reverse, List.append_nil] at hrestoreX'
  have hrestoreXEnd : (stepO^[1])
      (some (mulCfg .restoreMultiplicand true carry bits x [] [] sum.reverse [])) =
      some (mulCfg .restoreSum true carry bits x [] [] sum.reverse []) := by
    simpa [stepO] using mul_step_restoreMultiplicand_nil true carry bits x [] sum.reverse []
  have hrestoreSum := mul_restoreSum_iterate true carry bits x [] [] sum.reverse []
  have hrestoreSum' := hrestoreSum
  simp only [List.reverse_reverse, List.append_nil] at hrestoreSum'
  have hrestoreSumEnd : (stepO^[1])
      (some (mulCfg .restoreSum true carry bits x sum [] [] [])) =
      some (mulCfg .shiftFirst true carry bits x sum [] [] []) := by
    simpa [stepO] using mul_step_restoreSum_nil true carry bits x sum [] []
  have hshift := mul_shift_phase true carry a as bits sum
  have h02 := chain h0 h1
  have h03 := chain h02 hadd'
  have h04 := chain h03 haddEnd
  have h05 := chain h04 hrestoreX'
  have h06 := chain h05 hrestoreXEnd
  have h07 := chain h06 hrestoreSum'
  have h08 := chain h07 hrestoreSumEnd
  have hrun := chain h08 hshift
  simp only [List.length_reverse] at hrun
  have hsum : sum.length = x.length := by
    dsimp [sum]
    exact addBits_length_of_eq false hlen.symm
  have hexp : (2 * (a :: as).length + 3) +
      (1 + (sum.length + (1 + (x.length +
        (1 + (x.length + (1 + 1))))))) = 5 * x.length + 8 := by
    rw [hsum]
    change 2 * x.length + 3 +
      (1 + (x.length + (1 + (x.length + (1 + (x.length + (1 + 1))))))) = _
    omega
  rw [hexp] at hrun
  simpa [stepO, x, sum, carry] using hrun

def mulRunTime : List Bool → ℕ → ℕ
  | [], _ => 1
  | false :: bits, w => 2 * w + 5 + mulRunTime bits w
  | true :: bits, w => 5 * w + 8 + mulRunTime bits w

theorem mulRunTime_le (bits : List Bool) (w : ℕ) :
    mulRunTime bits w ≤ bits.length * (5 * w + 8) + 1 := by
  induction bits with
  | nil => simp [mulRunTime]
  | cons b bits ih =>
      cases b <;> simp only [mulRunTime, List.length_cons]
      · have : 2 * w + 5 ≤ 5 * w + 8 := by omega
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega

theorem mulMachine_fixed_time_le (w b : ℕ) :
    mulRunTime (fixedBits w b) w ≤ w * (5 * w + 8) + 1 := by
  simpa using mulRunTime_le (fixedBits w b) w

/-- Functional shift-and-add semantics mirrored by `mulMachine`. -/
def mulAccBits : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | b :: bs, multiplicand, acc =>
      mulAccBits bs (shiftLeftBits multiplicand)
        (if b then addBits multiplicand acc false else acc)

theorem mulAccBits_fixed_aux (k w a b z : ℕ) (hbfit : b < 2 ^ k) :
    mulAccBits (fixedBits k b) (fixedBits w a) (fixedBits w z) =
      fixedBits w (z + a * b) := by
  induction k generalizing a b z with
  | zero =>
      have : b = 0 := by simpa using hbfit
      subst b
      simp [fixedBits, mulAccBits]
  | succ k ih =>
      simp only [fixedBits, mulAccBits]
      have hdiv : b.div2 < 2 ^ k := by
        rw [pow_succ'] at hbfit
        rw [Nat.div2_val]
        omega
      cases hbit : b.bodd with
      | true =>
        simp only [hbit, if_true]
        rw [← fixedBits_add]
        rw [shiftLeftBits_fixed]
        rw [ih _ _ _ hdiv]
        congr 1
        rw [← Nat.bit_bodd_div2 b]
        simp [hbit, Nat.bit, pow_succ]
        ring
      | false =>
        simp only [hbit, Bool.false_eq_true, if_false]
        rw [shiftLeftBits_fixed, ih _ _ _ hdiv]
        congr 1
        rw [← Nat.bit_bodd_div2 b]
        simp [hbit, Nat.bit, pow_succ]
        ring

theorem mulAccBits_fixed (w a b z : ℕ) (hb : b < 2 ^ w) :
    mulAccBits (fixedBits w b) (fixedBits w a) (fixedBits w z) =
      fixedBits w (z + a * b) :=
  mulAccBits_fixed_aux w w a b z hb

theorem mulMachine_correct (bits multiplicand accumulator : List Bool)
    (w : ℕ) (hw : 0 < w) (hbits : bits.length ≤ w)
    (hm : multiplicand.length = w) (ha : accumulator.length = w) :
    ∃ finalMultiplicand : List Bool, finalMultiplicand.length = w ∧
      ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[mulRunTime bits w])
        (some (mulOuterCfg bits multiplicand accumulator)) =
      some (mulDoneCfg finalMultiplicand (mulAccBits bits multiplicand accumulator)) := by
  induction bits generalizing multiplicand accumulator with
  | nil =>
      refine ⟨multiplicand, hm, ?_⟩
      simpa [mulRunTime, mulAccBits] using mul_step_outer_nil multiplicand accumulator
  | cons b bits ih =>
      have hle : bits.length ≤ (b :: bits).length := by simp
      have htail : bits.length ≤ w := hle.trans hbits
      cases multiplicand with
      | nil => simp at hm; omega
      | cons m ms =>
        cases b with
        | false =>
            have hround := mul_false_round m ms bits accumulator
            have hm' : (shiftLeftBits (m :: ms)).length = w := by
              rw [shiftLeftBits_length, hm]
            rcases ih (shiftLeftBits (m :: ms)) accumulator htail hm' ha with
              ⟨final, hfinal, htailRun⟩
            refine ⟨final, hfinal, ?_⟩
            let stepO := fun o : Option mulMachine.Cfg => o.bind mulMachine.step
            have chain {r s : ℕ} {x y z : Option mulMachine.Cfg}
                (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
                (stepO^[s + r]) x = z := by rw [Function.iterate_add_apply, hr, hs]
            have hrun := chain hround htailRun
            have htime : mulRunTime bits w + (2 * (m :: ms).length + 5) =
                2 * w + 5 + mulRunTime bits w := by
              rw [hm]
              omega
            rw [htime] at hrun
            simpa [stepO, mulRunTime, mulAccBits] using hrun
        | true =>
            have hround := mul_true_round m ms bits accumulator (by omega)
            have hm' : (shiftLeftBits (m :: ms)).length = w := by
              rw [shiftLeftBits_length, hm]
            have hsum : (addBits (m :: ms) accumulator false).length = w := by
              rw [addBits_length_of_eq false (by omega), hm]
            rcases ih (shiftLeftBits (m :: ms))
                (addBits (m :: ms) accumulator false) htail hm' hsum with
              ⟨final, hfinal, htailRun⟩
            refine ⟨final, hfinal, ?_⟩
            let stepO := fun o : Option mulMachine.Cfg => o.bind mulMachine.step
            have chain {r s : ℕ} {x y z : Option mulMachine.Cfg}
                (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
                (stepO^[s + r]) x = z := by rw [Function.iterate_add_apply, hr, hs]
            have hrun := chain hround htailRun
            have htime : mulRunTime bits w + (5 * (m :: ms).length + 8) =
                5 * w + 8 + mulRunTime bits w := by
              rw [hm]
              omega
            rw [htime] at hrun
            simpa [stepO, mulRunTime, mulAccBits] using hrun

theorem mulMachine_fixed_correct_with_length (w a b : ℕ) (hw : 0 < w)
    (hb : b < 2 ^ w) :
    ∃ finalMultiplicand : List Bool, finalMultiplicand.length = w ∧
      ((fun o : Option mulMachine.Cfg => o.bind mulMachine.step)^[
        mulRunTime (fixedBits w b) w])
        (some (mulOuterCfg (fixedBits w b) (fixedBits w a) (fixedBits w 0))) =
      some (mulDoneCfg finalMultiplicand (fixedBits w (a * b))) := by
  rcases mulMachine_correct (fixedBits w b) (fixedBits w a) (fixedBits w 0)
      w hw (by simp) (by simp) (by simp) with ⟨final, hlen, hrun⟩
  refine ⟨final, hlen, ?_⟩
  rw [mulAccBits_fixed w a b 0 hb] at hrun
  simpa using hrun

end Lax51Proofs.RamToTM
end

-- Module 327/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMBoundedLiteralWordMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure BoundedLiteralControl (N : ℕ) where
  held : Option SparseSymbol
  remaining : Fin (N + 1)
  deriving DecidableEq, Fintype

def BoundedLiteralControl.initial {N n : ℕ} (hn : n ≤ N) :
    BoundedLiteralControl N :=
  ⟨none, ⟨n, by omega⟩⟩

def BoundedLiteralControl.advance {N : ℕ}
    (s : BoundedLiteralControl N) : BoundedLiteralControl N :=
  ⟨none, ⟨s.remaining.val.div2,
    lt_of_le_of_lt (Nat.div_le_self _ _) s.remaining.isLt⟩⟩

def boundedLiteralWordProgram (N : ℕ) : LiteralWordLabel →
    TM2.Stmt (fun _ : LiteralWordStack => SparseSymbol)
      LiteralWordLabel (BoundedLiteralControl N)
  | .emit =>
      .pop .query (fun s a => { s with held := a }) <|
        .branch (fun s => s.held.isNone)
          (.load (fun s => { s with held := none }) <| .goto fun _ => .restore)
          (.push .backup (fun s => s.held.getD (.bit false)) <|
            .push .result (fun s => .bit s.remaining.val.bodd) <|
              .load BoundedLiteralControl.advance <| .goto fun _ => .emit)
  | .restore =>
      .pop .backup (fun s a => { s with held := a }) <|
        .branch (fun s => s.held.isNone)
          (.load (fun s => { s with held := none }) <| .goto fun _ => .done)
          (.push .query (fun s => s.held.getD (.bit false)) <|
            .load (fun s => { s with held := none }) <| .goto fun _ => .restore)
  | .done => .halt

def boundedLiteralWordCfg (N : ℕ) (label : LiteralWordLabel)
    (remaining : Fin (N + 1)) (query backup result : List SparseSymbol) :
    TM2.Cfg (fun _ : LiteralWordStack => SparseSymbol)
      LiteralWordLabel (BoundedLiteralControl N) where
  l := some label
  var := ⟨none, remaining⟩
  stk := literalWordStacks query backup result

@[simp] theorem boundedLiteralWord_step_emit_nil (N : ℕ)
    (remaining : Fin (N + 1)) (backup result : List SparseSymbol) :
    TM2.step (boundedLiteralWordProgram N)
      (boundedLiteralWordCfg N .emit remaining [] backup result) =
    some (boundedLiteralWordCfg N .restore remaining [] backup result) := by
  simp [boundedLiteralWordProgram, boundedLiteralWordCfg, literalWordStacks]

@[simp] theorem boundedLiteralWord_step_emit_cons (N : ℕ)
    (remaining : Fin (N + 1)) (a : SparseSymbol)
    (query backup result : List SparseSymbol) :
    TM2.step (boundedLiteralWordProgram N)
      (boundedLiteralWordCfg N .emit remaining (a :: query) backup result) =
    some (boundedLiteralWordCfg N .emit
      ⟨remaining.val.div2,
        lt_of_le_of_lt (Nat.div_le_self _ _) remaining.isLt⟩
      query (a :: backup) (.bit remaining.val.bodd :: result)) := by
  simp [boundedLiteralWordProgram, BoundedLiteralControl.advance,
    boundedLiteralWordCfg, literalWordStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem boundedLiteralWord_step_restore_nil (N : ℕ)
    (remaining : Fin (N + 1)) (query result : List SparseSymbol) :
    TM2.step (boundedLiteralWordProgram N)
      (boundedLiteralWordCfg N .restore remaining query [] result) =
    some (boundedLiteralWordCfg N .done remaining query [] result) := by
  simp [boundedLiteralWordProgram, boundedLiteralWordCfg, literalWordStacks]

@[simp] theorem boundedLiteralWord_step_restore_cons (N : ℕ)
    (remaining : Fin (N + 1)) (a : SparseSymbol)
    (query backup result : List SparseSymbol) :
    TM2.step (boundedLiteralWordProgram N)
      (boundedLiteralWordCfg N .restore remaining query (a :: backup) result) =
    some (boundedLiteralWordCfg N .restore remaining
      (a :: query) backup result) := by
  simp [boundedLiteralWordProgram, boundedLiteralWordCfg,
    literalWordStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem boundedLiteralWord_emit_iterate (N : ℕ)
    (remaining : Fin (N + 1)) (query backup result : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : LiteralWordStack => SparseSymbol)
      LiteralWordLabel (BoundedLiteralControl N)) =>
        o.bind (TM2.step (boundedLiteralWordProgram N)))^[query.length])
      (some (boundedLiteralWordCfg N .emit remaining query backup result)) =
    some (boundedLiteralWordCfg N .emit
      ⟨remaining.val / 2 ^ query.length,
        lt_of_le_of_lt (Nat.div_le_self _ _) remaining.isLt⟩
      [] (query.reverse ++ backup)
      ((fixedBits query.length remaining.val).reverse.map SparseSymbol.bit ++
        result)) := by
  induction query generalizing remaining backup result with
  | nil => simp [boundedLiteralWordCfg, fixedBits]
  | cons a query ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, boundedLiteralWord_step_emit_cons]
      rw [ih]
      congr 2
      · apply Fin.ext
        simp only [Nat.div2_val, Nat.div_div_eq_div_mul, pow_succ]
        rw [Nat.mul_comm]
      · simp [List.reverse_cons, List.append_assoc]
      · simp [fixedBits, List.map_reverse, List.append_assoc]

theorem boundedLiteralWord_restore_iterate (N : ℕ)
    (remaining : Fin (N + 1)) (query backup result : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : LiteralWordStack => SparseSymbol)
      LiteralWordLabel (BoundedLiteralControl N)) =>
        o.bind (TM2.step (boundedLiteralWordProgram N)))^[backup.length])
      (some (boundedLiteralWordCfg N .restore remaining query backup result)) =
    some (boundedLiteralWordCfg N .restore remaining
      (backup.reverse ++ query) [] result) := by
  induction backup generalizing query with
  | nil => rfl
  | cons a backup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, boundedLiteralWord_step_restore_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem boundedLiteralWord_correct_exact (N n : ℕ) (hn : n ≤ N)
    (query result : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : LiteralWordStack => SparseSymbol)
      LiteralWordLabel (BoundedLiteralControl N)) =>
        o.bind (TM2.step (boundedLiteralWordProgram N)))^[
          2 * query.length + 2])
      (some (boundedLiteralWordCfg N .emit ⟨n, by omega⟩ query [] result)) =
    some (boundedLiteralWordCfg N .done
      ⟨n / 2 ^ query.length, by
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
      query []
      ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result)) := by
  let stepO := fun o : Option
      (TM2.Cfg (fun _ : LiteralWordStack => SparseSymbol)
        LiteralWordLabel (BoundedLiteralControl N)) =>
    o.bind (TM2.step (boundedLiteralWordProgram N))
  let initial : Fin (N + 1) := ⟨n, by omega⟩
  let remaining : Fin (N + 1) :=
    ⟨n / 2 ^ query.length,
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
  have h0 := boundedLiteralWord_emit_iterate N initial query [] result
  have h1raw := boundedLiteralWord_step_emit_nil N remaining query.reverse
    ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result)
  have h1 : (stepO^[1])
      (some (boundedLiteralWordCfg N .emit remaining [] query.reverse
        ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result))) =
    some (boundedLiteralWordCfg N .restore remaining [] query.reverse
      ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result)) := by
    simpa [stepO] using h1raw
  have h2 := boundedLiteralWord_restore_iterate N remaining [] query.reverse
    ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result)
  have h2' := h2
  simp only [List.reverse_reverse, List.append_nil] at h2'
  have h3raw := boundedLiteralWord_step_restore_nil N remaining query
    ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result)
  have h3 : (stepO^[1])
      (some (boundedLiteralWordCfg N .restore remaining query []
        ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result))) =
    some (boundedLiteralWordCfg N .done remaining query []
      ((fixedBits query.length n).reverse.map SparseSymbol.bit ++ result)) := by
    simpa [stepO] using h3raw
  have chain {r s : ℕ}
      {x y z : Option (TM2.Cfg (fun _ : LiteralWordStack => SparseSymbol)
        LiteralWordLabel (BoundedLiteralControl N))}
      (hr : (stepO^[r]) x = y) (hs : (stepO^[s]) y = z) :
      (stepO^[s + r]) x = z := by
    rw [Function.iterate_add_apply, hr, hs]
  have h0' := h0
  simp only [List.append_nil] at h0'
  have hrun := chain (chain (chain h0' h1) h2') h3
  simp only [List.length_reverse] at hrun
  have hexp : 1 + (query.length + (1 + query.length)) =
      2 * query.length + 2 := by omega
  rw [hexp] at hrun
  simpa [stepO, initial, remaining] using hrun

end Lax51Proofs.RamToTM
end

