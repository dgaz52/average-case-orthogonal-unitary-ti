/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0263
public import TI.M0274

@[expose] public section
set_option linter.all false

-- Module 269/1686: Mathproof.Meta.Problem18RootParserFlagFilter20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootParserFlagFilter20261001
open Problem18FiniteTransducer20261001 Problem18GuardedTransducer20261001
open Lax51.BinaryWordEncoding Turing

inductive Buffer
  | empty | one (a : Symbol) | two (a b : Symbol)
  deriving DecidableEq, Fintype

def buffered : Buffer → List Symbol
  | .empty=>[] | .one a=>[a] | .two a b=>[a,b]

def delay : Transducer Symbol Symbol Buffer where
  initial:=.empty
  next q a:=match q with
    | .empty=>(.one a,[])
    | .one b=>(.two b a,[])
    | .two b c=>(.two c a,[b])
  finish _:=[]
  next_bound q a:=by cases q <;> simp
  finish_bound _:=by simp

def accept : Buffer→Bool
  | .two .separator .one=>true
  | _=>false

theorem run_flag_one (q : Buffer) (xs : List Symbol) :
    run delay q (xs++[.separator,.one])=buffered q++xs := by
  induction xs generalizing q with
  | nil=>cases q <;> rfl
  | cons a xs ih=>
    change (delay.next q a).2++run delay (delay.next q a).1 (xs++[.separator,.one])=_
    rw [ih]
    cases q <;> rfl

theorem final_flag_one (q : Buffer) (xs : List Symbol) :
    finalState delay q (xs++[.separator,.one])=.two .separator .one := by
  induction xs generalizing q with
  | nil=>cases q <;> rfl
  | cons a xs ih=>simpa [finalState,delay] using ih (delay.next q a).1

theorem final_flag_zero (q : Buffer) (xs : List Symbol) :
    accept (finalState delay q (xs++[.separator]))=false := by
  induction xs generalizing q with
  | nil=>cases q with
    | empty=>rfl
    | one a=>cases a <;> rfl
    | two a b=>cases b <;> rfl
  | cons a xs ih=>simpa [finalState,delay] using ih (delay.next q a).1

theorem accepted (xs : List Nat) :
    guardedRun delay accept (encode (xs++[1]))=encode xs := by
  have he : encode (xs++[1])=encode xs++[.separator,.one] := by
    simp [encode,encodeNat,Nat.bits]
  rw [he,guardedRun,final_flag_one]
  simpa [accept,delay,buffered] using run_flag_one Buffer.empty (encode xs)

theorem rejected (xs : List Nat) :
    guardedRun delay accept (encode (xs++[0]))=[] := by
  have he : encode (xs++[0])=encode xs++[.separator] := by
    simp [encode,encodeNat,Nat.bits]
  rw [he,guardedRun,final_flag_zero]
  rfl

noncomputable def filterMachine := computable delay accept

theorem filter_finite (k : filterMachine.tm.K) : Finite (filterMachine.tm.Γ k) := by
  change Finite (Alphabet Symbol Symbol k)
  infer_instance

end Mathproof.Problem18RootParserFlagFilter20261001
end

-- Module 270/1686: Mathproof.Meta.Problem18RootWordCodec20261001
-- Third-party (see NOTICE B7): Contains portions adapted from ten-proofs (https://github.com/openai/ten-proofs), Copyright (c) OpenAI, Apache-2.0; modified 2026 by David Ganz.
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootWordCodec20261001
open Problem18FiniteTransducer20261001 Turing
open Lax51.BinaryWordEncoding (Symbol)

inductive ReadState | start | header | payload deriving DecidableEq, Fintype

def digit (b : Bool) : Symbol := if b then .one else .zero

def toRAM : Transducer Bool Symbol ReadState where
  initial:=.start
  next q b:=match q with
    | .start=>(if b then .payload else .start,[.separator])
    | .header=>(if b then .payload else .start,[])
    | .payload=>(.header,[digit b])
  finish _:=[]
  next_bound q b:=by cases q <;> simp
  finish_bound _:=by simp

def fromRAM : Transducer Symbol Bool Bool where
  initial:=false
  next seen s:=match s with
    | .separator=>(true,if seen then [false] else [])
    | .zero=>(seen,[true,false])
    | .one=>(seen,[true,true])
  finish seen:=if seen then [false] else []
  next_bound seen s:=by cases s <;> cases seen <;> simp
  finish_bound seen:=by cases seen <;> simp

def payload (bs : List Bool) : List Bool := bs.flatMap (fun b=>[true,b])

theorem delimit_eq_payload (bs : List Bool) :
    BitstringEncoding.delimit bs=payload bs++[false] := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [BitstringEncoding.delimit,payload,ih]

/-- Reused small proof from the registered TenProofsLean433 GapCVP source. -/
theorem encodePosNum_eq_bits (value : PosNum) :
    Computability.encodePosNum value = Nat.bits (value : ℕ) := by
  induction value with
  | one => rfl
  | bit0 value ih =>
      change false :: Computability.encodePosNum value =
        Nat.bits ((value : ℕ) + (value : ℕ))
      rw [← two_mul, Nat.bit0_bits]
      · exact congrArg (List.cons false) ih
      · exact Nat.ne_of_gt (PosNum.cast_pos value)
  | bit1 value ih =>
      change true :: Computability.encodePosNum value =
        Nat.bits ((value : ℕ) + (value : ℕ) + 1)
      rw [← two_mul, Nat.bit1_bits]
      exact congrArg (List.cons true) ih

theorem encodeNat_eq_bits (value : ℕ) :
    Computability.encodeNat value = Nat.bits value := by
  change Computability.encodeNum (value : Num) = Nat.bits value
  generalize hnum : (value : Num) = numeral
  have hvalue : (numeral : ℕ) = value := by
    rw [← hnum]
    exact Num.to_of_nat value
  cases numeral with
  | zero =>
      have hz : value = 0 := by simpa using hvalue.symm
      subst value
      rfl
  | pos positive =>
      change Computability.encodePosNum positive = Nat.bits value
      rw [← hvalue]
      exact encodePosNum_eq_bits positive

theorem rootEncode_cons (n : Nat) (ns : List Nat) :
    BitstringEncoding.bitEncode (n::ns)=
      BitstringEncoding.delimit n.bits++BitstringEncoding.bitEncode ns := by
  change BitstringEncoding.delimit (Computability.encodeNat n)++_=_
  rw [encodeNat_eq_bits]
  rfl

theorem toRAM_header_block (bs rest : List Bool) :
    run toRAM .header (BitstringEncoding.delimit bs++rest)=
      bs.map digit++run toRAM .start rest := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    change digit b::run toRAM .header (BitstringEncoding.delimit bs++rest)=digit b::(bs.map digit++run toRAM .start rest)
    rw [ih]

theorem toRAM_start_block (bs rest : List Bool) :
    run toRAM .start (BitstringEncoding.delimit bs++rest)=
      .separator::(bs.map digit++run toRAM .start rest) := by
  cases bs with
  | nil=>rfl
  | cons b bs=>
    change Symbol.separator::digit b::run toRAM .header (BitstringEncoding.delimit bs++rest)=Symbol.separator::digit b::(bs.map digit++run toRAM .start rest)
    rw [toRAM_header_block]

theorem toRAM_encode (ns : List Nat) :
    run toRAM .start (BitstringEncoding.bitEncode ns)=Lax51.BinaryWordEncoding.encode ns := by
  induction ns with
  | nil=>rfl
  | cons n ns ih=>
    rw [rootEncode_cons,toRAM_start_block,ih]
    rfl

theorem fromRAM_digits (bs : List Bool) (rest : List Symbol) :
    run fromRAM true (bs.map digit++rest)=payload bs++run fromRAM true rest := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    cases b <;> change true::_::run fromRAM true (bs.map digit++rest)=true::_::(payload bs++run fromRAM true rest) <;> rw [ih]

theorem fromRAM_encode_state (seen : Bool) (ns : List Nat) :
    run fromRAM seen (Lax51.BinaryWordEncoding.encode ns)=
      (if seen then [false] else [])++BitstringEncoding.bitEncode ns := by
  induction ns generalizing seen with
  | nil=>cases seen <;> rfl
  | cons n ns ih=>
    change run fromRAM seen (.separator::(n.bits.map digit++Lax51.BinaryWordEncoding.encode ns))=_
    rw [run]
    change (if seen then [false] else [])++run fromRAM true (n.bits.map digit++Lax51.BinaryWordEncoding.encode ns)=_
    rw [fromRAM_digits,ih,rootEncode_cons,delimit_eq_payload]
    simp [List.append_assoc]

theorem fromRAM_encode (ns : List Nat) :
    run fromRAM false (Lax51.BinaryWordEncoding.encode ns)=BitstringEncoding.bitEncode ns := by
  simpa using fromRAM_encode_state false ns

/-- Actual finite machine converting the root's bits to the activated RAM encoding. -/
noncomputable def rootToRAM : TM2ComputableInPolyTime
    (BitstringEncoding.bitEncode : List Nat→List Bool) Lax51.BinaryWordEncoding.encode id where
  tm:=(computable toRAM).tm
  inputAlphabet:=(computable toRAM).inputAlphabet
  outputAlphabet:=(computable toRAM).outputAlphabet
  time:=(computable toRAM).time
  outputsFun ns:=by
    have hi : toRAM.initial=ReadState.start:=rfl
    simpa only [id_eq,hi,toRAM_encode] using (computable toRAM).outputsFun (BitstringEncoding.bitEncode ns)

/-- Actual finite machine converting the activated RAM encoding to root bits. -/
noncomputable def ramToRoot : TM2ComputableInPolyTime
    Lax51.BinaryWordEncoding.encode (BitstringEncoding.bitEncode : List Nat→List Bool) id where
  tm:=(computable fromRAM).tm
  inputAlphabet:=(computable fromRAM).inputAlphabet
  outputAlphabet:=(computable fromRAM).outputAlphabet
  time:=(computable fromRAM).time
  outputsFun ns:=by
    have hi : fromRAM.initial=false:=rfl
    simpa only [id_eq,hi,fromRAM_encode] using (computable fromRAM).outputsFun (Lax51.BinaryWordEncoding.encode ns)

end Mathproof.Problem18RootWordCodec20261001
end

-- Module 271/1686: Mathproof.Meta.Problem18RootSyntaxMachine20261001
-- End of third-party portion.
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootSyntaxMachine20261001
open Problem18FiniteTransducer20261001 Problem18RootWordCodec20261001 BitstringEncoding Turing

/-- A delimiter header may only finish between complete blocks. -/
def syntaxTransducer : Transducer Bool Bool ReadState where
  initial:=.start
  next q b:=((toRAM.next q b).1,[])
  finish q:=[decide (q=ReadState.start)]
  next_bound _ _:=by simp
  finish_bound _:=by simp

def wellFormed : ReadState → List Bool → Bool
  | q,[]=>decide (q=ReadState.start)
  | q,b::bs=>wellFormed (toRAM.next q b).1 bs

theorem syntax_run (q : ReadState) (xs : List Bool) : run syntaxTransducer q xs=[wellFormed q xs] := by
  induction xs generalizing q with
  | nil=>rfl
  | cons b bs ih=>exact ih (toRAM.next q b).1

theorem header_block (bs rest : List Bool) :
    wellFormed .header (delimit bs++rest)=wellFormed .start rest := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>exact ih

theorem start_block (bs rest : List Bool) :
    wellFormed .start (delimit bs++rest)=wellFormed .start rest := by
  cases bs with
  | nil=>rfl
  | cons b bs=>exact header_block bs rest

/-- The actual parser consumes a positive number of bits whenever a block succeeds. -/
theorem undelimit_suffix (xs block rest : List Bool) (h : undelimit xs=some (block,rest)) :
    xs=delimit block++rest := by
  induction xs using undelimit.induct generalizing block rest with
  | case1 rest' =>
    simp only [undelimit,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | case2 b input ih=>
    obtain ⟨⟨tail,r⟩,ht,he⟩:=Option.map_eq_some_iff.mp h
    cases he
    change true::b::input=true::b::(delimit tail++r)
    rw [ih tail r ht]
  | case3 xs => simp [undelimit] at h

/-- No numeric coercion or guessed dimension is used to recognize block syntaxTransducer. -/
theorem wellFormed_iff_blocks (xs : List Bool) :
    wellFormed .start xs=true ↔ ∃blocks,undelimitBlocks xs=some blocks := by
  suffices h : ∀fuel xs,xs.length≤fuel →
      (wellFormed .start xs=true ↔ ∃blocks,undelimitBlocksAux fuel xs=some blocks) by
    exact h xs.length xs le_rfl
  intro fuel
  induction fuel with
  | zero=>
    intro xs hx
    cases xs with
    | nil=>simp [wellFormed,undelimitBlocksAux]
    | cons b bs=>simp at hx
  | succ fuel ih=>
    intro xs hx
    cases xs with
    | nil=>simp [wellFormed,undelimitBlocksAux]
    | cons b bs=>
      cases hd : undelimit (b::bs) with
      | none=>
        have hf : wellFormed .start (b::bs)=false := by
          have haux : ∀xs,undelimit xs=none → wellFormed .header xs=false := by
            intro ys
            induction ys using undelimit.induct with
            | case1 rest=>simp [undelimit]
            | case2 c rest ihr=>
              intro hh
              have ht : undelimit rest=none := by simpa [undelimit] using hh
              exact ihr ht
            | case3 ys hfalse htrue=>
              intro hh
              cases ys with
              | nil=>rfl
              | cons a ys=>
                cases a with
                | false=>exact False.elim (hfalse _ rfl)
                | true=>cases ys with
                  | nil=>rfl
                  | cons c ys=>exact False.elim (htrue _ _ rfl)
          cases b with
          | false=>simp [undelimit] at hd
          | true=>cases bs with
            | nil=>rfl
            | cons c cs=>
              change wellFormed .header cs=false
              apply haux cs
              simpa [undelimit] using hd
        simp [undelimitBlocksAux,hd,hf]
      | some pair=>
        obtain ⟨block,rest⟩:=pair
        have hs:=undelimit_suffix (b::bs) block rest hd
        have hl : rest.length≤fuel := by
          have hlen:=congrArg List.length hs
          simp only [List.length_cons,List.length_append,length_delimit] at hlen
          simp only [List.length_cons] at hx
          omega
        rw [show wellFormed .start (b::bs)=wellFormed .start rest by rw [hs,start_block]]
        rw [ih rest hl]
        simp only [undelimitBlocksAux,hd,Option.bind_some]
        constructor
        · rintro ⟨tail,ht⟩; exact ⟨block::tail,by simp [ht]⟩
        · rintro ⟨tail,ht⟩
          obtain ⟨r,hr,_⟩:=Option.map_eq_some_iff.mp ht
          exact ⟨r,hr⟩

noncomputable def syntaxMachine : TM2ComputableInPolyTime id id
    (fun xs : List Bool=>[wellFormed .start xs]) := by
  have he : run syntaxTransducer syntaxTransducer.initial=(fun xs=>[wellFormed .start xs]) :=
    funext (fun xs=>syntax_run .start xs)
  rw [←he]
  exact computable syntaxTransducer

theorem syntax_machine_exists : Nonempty (TM2ComputableInPolyTime id id
    (fun xs : List Bool=>[wellFormed .start xs])) := ⟨syntaxMachine⟩

end Mathproof.Problem18RootSyntaxMachine20261001
end

-- Module 272/1686: Mathproof.Meta.Problem18RootNormalizedWordCodec20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootNormalizedWordCodec20261001
open Problem18FiniteTransducer20261001 Problem18RootWordCodec20261001
open Problem18RootSyntaxMachine20261001 BitstringEncoding Turing
open Lax51.BinaryWordEncoding (Symbol)

inductive State | start | header (last : Bool) | payload deriving DecidableEq,Fintype

/-- Match the actual Mathlib natural decoder even on noncanonical blocks.
It interprets a trailing zero as followed by an implicit leading one. -/
def complete (last : Bool) : List Bool → List Bool
  | []=>if last then [] else [true]
  | b::bs=>b::complete b bs

def normalized : Transducer Bool Symbol State where
  initial:=.start
  next q b:=match q with
    | .start=>(if b then .payload else .start,[.separator])
    | .header last=>(if b then .payload else .start,if b || last then [] else [.one])
    | .payload=>(.header b,[digit b])
  finish q:=match q with
    | .header false=>[.one]
    | _=>[]
  next_bound q b:=by
    cases q with
    | start=>cases b <;> simp
    | payload=>simp
    | header last=>cases last <;> cases b <;> simp
  finish_bound q:=by cases q with
    | start=>simp
    | payload=>simp
    | header b=>cases b <;> simp

theorem encode_decode_pos (b : Bool) (bs : List Bool) :
    Computability.encodePosNum (Computability.decodePosNum (b::bs))=b::complete b bs := by
  induction bs generalizing b with
  | nil=>cases b <;> rfl
  | cons c cs ih=>
    cases b <;> simp [Computability.decodePosNum,Computability.encodePosNum,complete,ih]

theorem decoded_bits (bs : List Bool) :
    (Computability.decodeNat bs).bits=match bs with
      | []=>[]
      | b::rest=>b::complete b rest := by
  cases bs with
  | nil=>rfl
  | cons b bs=>
    simp only [Computability.decodeNat,Computability.decodeNum,List.cons_ne_nil,if_false,
      PosNum.cast_to_num,Num.cast_pos]
    change Nat.bits (Computability.decodePosNum (b::bs) : Nat)=_
    rw [←encodePosNum_eq_bits,encode_decode_pos]

theorem header_block (last : Bool) (bs rest : List Bool) :
    run normalized (.header last) (delimit bs++rest)=
      (complete last bs).map digit++run normalized .start rest := by
  induction bs generalizing last with
  | nil=>cases last <;> rfl
  | cons b bs ih=>
    change digit b::run normalized (.header b) (delimit bs++rest)=
      digit b::((complete b bs).map digit++run normalized .start rest)
    rw [ih]

theorem start_block (bs rest : List Bool) :
    run normalized .start (delimit bs++rest)=
      Symbol.separator::((Computability.decodeNat bs).bits.map digit++run normalized .start rest) := by
  rw [decoded_bits]
  cases bs with
  | nil=>rfl
  | cons b bs=>
    change Symbol.separator::digit b::run normalized (.header b) (delimit bs++rest)=_
    rw [header_block]
    rfl

/-- Every successful syntactic parse, including noncanonical numeric blocks,
is converted to the exact canonical RAM encoding of its decoded naturals. -/
theorem normalized_blocks (fuel : Nat) (xs : List Bool) (blocks : List (List Bool))
    (h : undelimitBlocksAux fuel xs=some blocks) :
    run normalized .start xs=Lax51.BinaryWordEncoding.encode (blocks.map Computability.decodeNat) := by
  induction fuel generalizing xs blocks with
  | zero=>
    cases xs with
    | nil=>simp only [undelimitBlocksAux,Option.some.injEq] at h; subst blocks; rfl
    | cons b bs=>simp [undelimitBlocksAux] at h
  | succ fuel ih=>
    cases xs with
    | nil=>simp only [undelimitBlocksAux,Option.some.injEq] at h; subst blocks; rfl
    | cons b bs=>
      change ((undelimit (b::bs)).bind fun pair=>
        (undelimitBlocksAux fuel pair.2).map (pair.1::·))=some blocks at h
      obtain ⟨⟨block,rest⟩,hd,ht⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨tail,hrest,he⟩:=Option.map_eq_some_iff.mp ht
      subst blocks
      rw [undelimit_suffix _ _ _ hd,start_block,ih rest tail hrest]
      rfl

theorem normalized_decode (xs : List Bool) (ns : List Nat) (h : bitDecode xs=some ns) :
    run normalized .start xs=Lax51.BinaryWordEncoding.encode ns := by
  change ((undelimitBlocks xs).bind fun blocks=>
    blocks.mapM (bitDecode : List Bool→Option Nat))=some ns at h
  obtain ⟨blocks,hb,hn⟩:=Option.bind_eq_some_iff.mp h
  rw [Problem18RootParserBounds20261001.natural_blocks_decode,Option.some.injEq] at hn
  subst ns
  exact normalized_blocks xs.length xs blocks hb

end Mathproof.Problem18RootNormalizedWordCodec20261001
end

-- Module 273/1686: Mathproof.Meta.Problem18RootGuardedWordParser20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootGuardedWordParser20261001
open Problem18RootNormalizedWordCodec20261001 Problem18RootSyntaxMachine20261001
open Problem18RootWordCodec20261001 Problem18GuardedTransducer20261001
open BitstringEncoding Turing

/-- Missing blocks are rejected before numeric header validation or allocation. -/
def decodedWords (xs : List Bool) : List Nat := (bitDecode xs : Option (List Nat)).getD []

def accept : Problem18RootNormalizedWordCodec20261001.State→Bool := fun q=>decide (q=.start)

def forget : Problem18RootNormalizedWordCodec20261001.State→ReadState
  | .start=>.start
  | .header _=>.header
  | .payload=>.payload

theorem final_state_syntax (q : Problem18RootNormalizedWordCodec20261001.State) (xs : List Bool) :
    accept (finalState normalized q xs)=wellFormed (forget q) xs := by
  induction xs generalizing q with
  | nil=>cases q <;> rfl
  | cons b bs ih=>
    rw [finalState,ih]
    cases q with
    | start=>cases b <;> rfl
    | payload=>rfl
    | header last=>cases b <;> rfl

theorem syntactic_success_iff (xs : List Bool) :
    wellFormed .start xs=true ↔ ∃ns : List Nat,bitDecode xs=some ns := by
  rw [wellFormed_iff_blocks]
  constructor
  · rintro ⟨blocks,hb⟩
    refine ⟨blocks.map Computability.decodeNat,?_⟩
    change ((undelimitBlocks xs).bind fun blocks=>
      blocks.mapM (bitDecode : List Bool→Option Nat))=some _
    rw [hb,Option.bind_some,Problem18RootParserBounds20261001.natural_blocks_decode]
  · rintro ⟨ns,h⟩
    change ((undelimitBlocks xs).bind fun blocks=>
      blocks.mapM (bitDecode : List Bool→Option Nat))=some ns at h
    obtain ⟨blocks,hb,_⟩:=Option.bind_eq_some_iff.mp h
    exact ⟨blocks,hb⟩

/-- Exact all-string semantics: successful blocks use the actual decoder;
malformed syntax yields the canonical empty list, which the header rejects. -/
theorem guarded_decode (xs : List Bool) :
    guardedRun normalized accept xs=Lax51.BinaryWordEncoding.encode (decodedWords xs) := by
  unfold guardedRun
  rw [final_state_syntax]
  change (if wellFormed .start xs then Problem18FiniteTransducer20261001.run normalized .start xs else [])=_
  cases h : (bitDecode xs : Option (List Nat)) with
  | none=>
    have hn : wellFormed .start xs=false := by
      cases hw : wellFormed .start xs with
      | false=>rfl
      | true=>obtain ⟨ns,hs⟩:=(syntactic_success_iff xs).mp hw; simp [h] at hs
    simp [hn,decodedWords,h,Lax51.BinaryWordEncoding.encode]
  | some ns=>
    have hw:=(syntactic_success_iff xs).mpr ⟨ns,h⟩
    simp only [hw,if_true,decodedWords,h,Option.getD_some]
    exact normalized_decode xs ns h

noncomputable def decoderMachine : TM2ComputableInPolyTime id Lax51.BinaryWordEncoding.encode decodedWords where
  tm:=(Problem18GuardedTransducer20261001.computable normalized accept).tm
  inputAlphabet:=(Problem18GuardedTransducer20261001.computable normalized accept).inputAlphabet
  outputAlphabet:=(Problem18GuardedTransducer20261001.computable normalized accept).outputAlphabet
  time:=(Problem18GuardedTransducer20261001.computable normalized accept).time
  outputsFun xs:=by
    simpa only [guarded_decode, id_eq] using
      (Problem18GuardedTransducer20261001.computable normalized accept).outputsFun xs

theorem decoder_finite (k : decoderMachine.tm.K) : Finite (decoderMachine.tm.Γ k) := by
  change Finite (Problem18FiniteTransducer20261001.Alphabet Bool Lax51.BinaryWordEncoding.Symbol k)
  infer_instance

theorem decoder_roundtrip (ns : List Nat) : decodedWords (bitEncode ns)=ns := by
  simp [decodedWords,bitDecode_bitEncode]

end Mathproof.Problem18RootGuardedWordParser20261001
end

-- Module 274/1686: Mathproof.Meta.Problem18TM2Composition20260930
-- Third-party (see NOTICE B7): Adapted from ten-proofs (https://github.com/openai/ten-proofs), Copyright (c) OpenAI, Apache-2.0; modified 2026 by David Ganz.
section
/-! Reused from the registered TenProofsLean433/GapCVP.lean
TMComposition namespace (source lines 697–1734), with its two encoding aliases
and local Lean-version transport/simplifier repairs.
This is the concrete finite TM2 sequential-composition compiler and its
operational polynomial-time proof; not an assumed compiler interface.
The original source remains in its registered historical environment.
-/
noncomputable section
open StateTransition (EvalsToInTime)
namespace Problem18TM2Composition20260930
abbrev bitEncoding : List Bool → List Bool := id
abbrev BitTM (f : List Bool → List Bool) :=
  Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f

namespace TMComposition

open Turing

abbrev Stack (first second : FinTM2) :=
  first.K ⊕ { k : second.K // k ≠ second.k₀ }

abbrev alphabet (first second : FinTM2) : Stack first second → Type
  | .inl k => first.Γ k
  | .inr k => second.Γ k.val

abbrev Label (first second : FinTM2) := first.Λ ⊕ second.Λ

abbrev InternalState (first second : FinTM2) := first.σ × second.σ

def statementPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => statementPushCount q + 1
  | .peek _ _ q => statementPushCount q
  | .pop _ _ q => statementPushCount q
  | .load _ q => statementPushCount q
  | .branch _ yes no =>
      max (statementPushCount yes) (statementPushCount no)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_stack_length_le
    {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ)
    (sourceStacks : ∀ k, List (Γ k)) (target : K) :
    ((Turing.TM2.stepAux q v sourceStacks).stk target).length ≤
      (sourceStacks target).length + statementPushCount q := by
  induction q generalizing v sourceStacks with
  | push k p q ih =>
      have h := ih v (Function.update sourceStacks k
        (p v :: sourceStacks k))
      by_cases hk : target = k
      · subst target
        simp [Turing.TM2.stepAux, statementPushCount] at h ⊢
        omega
      · simp [Turing.TM2.stepAux, statementPushCount,
          Function.update, hk] at h ⊢
        omega
  | peek k p q ih =>
      simpa [Turing.TM2.stepAux, statementPushCount] using
        ih (p v (sourceStacks k).head?) sourceStacks
  | pop k p q ih =>
      have h := ih (p v (sourceStacks k).head?)
        (Function.update sourceStacks k (sourceStacks k).tail)
      by_cases hk : target = k
      · subst target
        simp [Turing.TM2.stepAux, statementPushCount] at h ⊢
        omega
      · simpa [Turing.TM2.stepAux, statementPushCount,
          Function.update, hk] using h
  | load p q ih =>
      simpa [Turing.TM2.stepAux, statementPushCount] using
        ih (p v) sourceStacks
  | branch p yes no ihYes ihNo =>
      cases hp : p v with
      | false =>
          have h := ihNo v sourceStacks
          simp [Turing.TM2.stepAux, statementPushCount, hp] at h ⊢
          omega
      | true =>
          have h := ihYes v sourceStacks
          simp [Turing.TM2.stepAux, statementPushCount, hp] at h ⊢
          omega
  | goto p => simp [Turing.TM2.stepAux, statementPushCount]
  | halt => simp [Turing.TM2.stepAux, statementPushCount]

noncomputable def maxPushPerStep (tm : Turing.FinTM2) : ℕ := by
  classical
  letI : Fintype tm.Λ := tm.ΛFin
  exact Finset.univ.sup fun label => statementPushCount (tm.m label)

theorem statementPushCount_le_max
    (tm : Turing.FinTM2) (label : tm.Λ) :
    statementPushCount (tm.m label) ≤ maxPushPerStep tm := by
  classical
  letI : Fintype tm.Λ := tm.ΛFin
  change statementPushCount (tm.m label) ≤
    (Finset.univ : Finset tm.Λ).sup
      (fun q => statementPushCount (tm.m q))
  exact Finset.le_sup
    (f := fun q : tm.Λ => statementPushCount (tm.m q))
    (Finset.mem_univ label)

theorem step_stack_length_le (tm : Turing.FinTM2)
    (c c' : tm.Cfg) (h : tm.step c = some c') (target : tm.K) :
    (c'.stk target).length ≤
      (c.stk target).length + maxPushPerStep tm := by
  rcases c with ⟨l, v, sourceStacks⟩
  cases l with
  | none => simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some label =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
      have hc := Option.some.inj h
      subst c'
      exact (stepAux_stack_length_le (tm.m label) v
        sourceStacks target).trans
        (Nat.add_le_add_left (statementPushCount_le_max tm label) _)

theorem iterate_stack_length_le (tm : Turing.FinTM2)
    (steps : ℕ) (c c' : tm.Cfg)
    (h : ((fun state : Option tm.Cfg => state.bind tm.step)^[steps])
      (some c) = some c') (target : tm.K) :
    (c'.stk target).length ≤
      (c.stk target).length + steps * maxPushPerStep tm := by
  induction steps generalizing c with
  | zero =>
      have hc : c = c' := Option.some.inj (by simpa using h)
      subst c'
      simp
  | succ steps ih =>
      have hnext :
          ((fun state : Option tm.Cfg => state.bind tm.step)^[steps])
            (tm.step c) = some c' := by
        simpa only [Function.iterate_succ_apply, Option.bind_some] using h
      cases hs : tm.step c with
      | none =>
          rw [hs] at hnext
          have hfixed :
              ((fun state : Option tm.Cfg => state.bind tm.step)^[steps])
                none = none :=
            Function.iterate_fixed (by rfl) steps
          rw [hfixed] at hnext
          cases hnext
      | some middle =>
          have htail :
              ((fun state : Option tm.Cfg => state.bind tm.step)^[steps])
                (some middle) = some c' := by
            simpa only [hs] using hnext
          have hfirst := step_stack_length_le tm c middle hs target
          have hrest := ih middle htail
          simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using
            hrest.trans (Nat.add_le_add_right hfirst _)

theorem evals_stack_length_le (tm : Turing.FinTM2)
    (c c' : tm.Cfg)
    (h : StateTransition.EvalsTo tm.step c (some c'))
    (target : tm.K) :
    (c'.stk target).length ≤
      (c.stk target).length + h.steps * maxPushPerStep tm := by
  apply iterate_stack_length_le tm h.steps c c' _ target
  exact h.evals_in_steps

theorem iterate_map_of_some
    {α β : Type} (stepA : α → Option α) (stepB : β → Option β)
    (translate : α → β)
    (hstep : ∀ a a', stepA a = some a' →
      stepB (translate a) = some (translate a'))
    (steps : ℕ) (a a' : α)
    (h : ((fun state : Option α => state.bind stepA)^[steps])
      (some a) = some a') :
    ((fun state : Option β => state.bind stepB)^[steps])
      (some (translate a)) = some (translate a') := by
  induction steps generalizing a with
  | zero =>
      have ha : a = a' := Option.some.inj (by simpa using h)
      subst a'
      simp
  | succ steps ih =>
      have hnext :
          ((fun state : Option α => state.bind stepA)^[steps])
            (stepA a) = some a' := by
        simpa only [Function.iterate_succ_apply, Option.bind_some] using h
      cases hs : stepA a with
      | none =>
          rw [hs] at hnext
          have hfixed :
              ((fun state : Option α => state.bind stepA)^[steps])
                none = none :=
            Function.iterate_fixed (by rfl) steps
          rw [hfixed] at hnext
          cases hnext
      | some middle =>
          have htail :
              ((fun state : Option α => state.bind stepA)^[steps])
                (some middle) = some a' := by
            simpa only [hs] using hnext
          have htranslated := hstep a middle hs
          simpa only [Function.iterate_succ_apply,
            Option.bind_some, htranslated] using ih middle htail

def evalsToInTime_map_of_step
    {α β : Type} (stepA : α → Option α) (stepB : β → Option β)
    (translate : α → β)
    (hstep : ∀ a a', stepA a = some a' →
      stepB (translate a) = some (translate a'))
    {a a' : α} {budget : ℕ}
    (h : EvalsToInTime stepA a (some a') budget) :
    EvalsToInTime stepB (translate a) (some (translate a')) budget where
  steps := h.steps
  evals_in_steps :=
    iterate_map_of_some stepA stepB translate hstep
      h.steps a a' h.evals_in_steps
  steps_le_m := h.steps_le_m

@[simp] theorem cast_list_length {α β : Type}
    (h : α = β) (xs : List α) :
    (cast (congrArg List h) xs).length = xs.length := by
  cases h
  rfl

theorem outputsInTime_length_le (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁))
    (budget : ℕ)
    (h : Turing.TM2OutputsInTime tm input (some output) budget) :
    output.length ≤ input.length + budget * maxPushPerStep tm := by
  have hrun := evals_stack_length_le tm
    (Turing.initList tm input) (Turing.haltList tm output)
    h.toEvalsTo tm.k₁
  have hsteps : h.steps * maxPushPerStep tm ≤
      budget * maxPushPerStep tm :=
    Nat.mul_le_mul_right _ h.steps_le_m
  by_cases hk : tm.k₁ = tm.k₀
  · simp [Turing.initList, Turing.haltList, hk] at hrun
    exact hrun.trans (Nat.add_le_add_left hsteps _)
  · simp [Turing.initList, Turing.haltList, hk] at hrun
    exact hrun.trans (by omega)

theorem natPolynomial_eval_monotone (p : Polynomial ℕ) :
    Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      intro a b hab
      simpa [Polynomial.eval_add] using
        Nat.add_le_add (hp hab) (hq hab)
  | monomial n a =>
      intro x y hxy
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left hxy n)

theorem polynomialComputer_output_length_le
    {f : List Bool → List Bool}
    (first : BitTM f)
    (x : List Bool) :
    (f x).length ≤
      x.length + first.time.eval x.length * maxPushPerStep first.tm := by
  have h := outputsInTime_length_le first.tm
    (List.map first.inputAlphabet.invFun (bitEncoding x))
    (List.map first.outputAlphabet.invFun (bitEncoding (f x)))
    (first.time.eval (bitEncoding x).length)
    (first.outputsFun x)
  simpa [bitEncoding] using h

noncomputable def outputLengthPolynomial
    {f : List Bool → List Bool}
    (first : BitTM f) :
    Polynomial ℕ :=
  Polynomial.X + Polynomial.C (maxPushPerStep first.tm) * first.time

theorem outputLengthPolynomial_bounds
    {f : List Bool → List Bool}
    (first : BitTM f)
    (x : List Bool) :
    (f x).length ≤ (outputLengthPolynomial first).eval x.length := by
  simpa [outputLengthPolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Nat.mul_comm] using polynomialComputer_output_length_le first x

noncomputable def compositeTimePolynomial
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g) :
    Polynomial ℕ :=
  first.time + second.time.comp (outputLengthPolynomial first)

theorem compositeTimePolynomial_bounds
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (x : List Bool) :
    first.time.eval x.length + second.time.eval (f x).length ≤
      (compositeTimePolynomial first second).eval x.length := by
  have hmiddle := outputLengthPolynomial_bounds first x
  have hsecond := natPolynomial_eval_monotone second.time hmiddle
  simpa [compositeTimePolynomial, Polynomial.eval_add,
    Polynomial.eval_comp] using
      Nat.add_le_add_left hsecond (first.time.eval x.length)

noncomputable def secondStack (first second : FinTM2) (k : second.K) :
    Stack first second :=
  if h : k = second.k₀ then .inl first.k₁ else .inr ⟨k, h⟩

noncomputable def secondAlphabetEquiv
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (k : second.tm.K) :
    second.tm.Γ k ≃
      alphabet first.tm second.tm (secondStack first.tm second.tm k) := by
  classical
  unfold secondStack
  split_ifs with h
  · subst k
    exact second.inputAlphabet.trans first.outputAlphabet.symm
  · exact Equiv.refl (second.tm.Γ k)

def liftFirstStmt (first second : FinTM2) :
    Turing.TM2.Stmt first.Γ first.Λ first.σ →
      Turing.TM2.Stmt (alphabet first second)
        (Label first second) (InternalState first second)
  | .push k f q =>
      .push (.inl k) (fun s => f s.1) (liftFirstStmt first second q)
  | .peek k f q =>
      .peek (.inl k) (fun s x => (f s.1 x, s.2))
        (liftFirstStmt first second q)
  | .pop k f q =>
      .pop (.inl k) (fun s x => (f s.1 x, s.2))
        (liftFirstStmt first second q)
  | .load f q =>
      .load (fun s => (f s.1, s.2)) (liftFirstStmt first second q)
  | .branch f yes no =>
      .branch (fun s => f s.1)
        (liftFirstStmt first second yes) (liftFirstStmt first second no)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr second.main)

noncomputable def liftSecondStmt
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g) :
    Turing.TM2.Stmt second.tm.Γ second.tm.Λ second.tm.σ →
      Turing.TM2.Stmt (alphabet first.tm second.tm)
        (Label first.tm second.tm) (InternalState first.tm second.tm)
  | .push k p q => by
      classical
      by_cases hk : k = second.tm.k₀
      · subst k
        exact .push (.inl first.tm.k₁)
          (fun s => (second.inputAlphabet.trans first.outputAlphabet.symm)
            (p s.2))
          (liftSecondStmt first second q)
      · exact .push (.inr ⟨k, hk⟩) (fun s => p s.2)
          (liftSecondStmt first second q)
  | .peek k p q => by
      classical
      by_cases hk : k = second.tm.k₀
      · subst k
        exact .peek (.inl first.tm.k₁)
          (fun s x => (s.1, p s.2
            (x.map (first.outputAlphabet.trans second.inputAlphabet.symm))))
          (liftSecondStmt first second q)
      · exact .peek (.inr ⟨k, hk⟩)
          (fun s x => (s.1, p s.2 x))
          (liftSecondStmt first second q)
  | .pop k p q => by
      classical
      by_cases hk : k = second.tm.k₀
      · subst k
        exact .pop (.inl first.tm.k₁)
          (fun s x => (s.1, p s.2
            (x.map (first.outputAlphabet.trans second.inputAlphabet.symm))))
          (liftSecondStmt first second q)
      · exact .pop (.inr ⟨k, hk⟩)
          (fun s x => (s.1, p s.2 x))
          (liftSecondStmt first second q)
  | .load p q =>
      .load (fun s => (s.1, p s.2)) (liftSecondStmt first second q)
  | .branch p yes no =>
      .branch (fun s => p s.2)
        (liftSecondStmt first second yes) (liftSecondStmt first second no)
  | .goto p => .goto (fun s => .inr (p s.2))
  | .halt => .halt

noncomputable def machine
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g) :
    Turing.FinTM2 := by
  classical
  letI : Fintype first.tm.K := first.tm.kFin
  letI : Fintype second.tm.K := second.tm.kFin
  letI : Fintype first.tm.Λ := first.tm.ΛFin
  letI : Fintype second.tm.Λ := second.tm.ΛFin
  letI : Fintype first.tm.σ := first.tm.σFin
  letI : Fintype second.tm.σ := second.tm.σFin
  letI : Fintype (first.tm.Γ first.tm.k₀) := first.tm.Γk₀Fin
  letI : Fintype
      (alphabet first.tm second.tm (.inl first.tm.k₀)) :=
    first.tm.Γk₀Fin
  exact {
    K := Stack first.tm second.tm
    k₀ := .inl first.tm.k₀
    k₁ := secondStack first.tm second.tm second.tm.k₁
    Γ := alphabet first.tm second.tm
    Λ := Label first.tm second.tm
    main := .inl first.tm.main
    σ := InternalState first.tm second.tm
    initialState := (first.tm.initialState, second.tm.initialState)
    m := fun
      | .inl label => liftFirstStmt first.tm second.tm (first.tm.m label)
      | .inr label => liftSecondStmt first second (second.tm.m label)
  }

noncomputable def auxiliary
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g) :
    Turing.TM2ComputableAux Bool Bool where
  tm := machine first second
  inputAlphabet := first.inputAlphabet
  outputAlphabet :=
    (secondAlphabetEquiv first second second.tm.k₁).symm.trans
      second.outputAlphabet

def firstStacks (first second : FinTM2)
    (sourceStacks : ∀ k, List (first.Γ k)) :
    (k : Stack first second) → List (alphabet first second k)
  | .inl k => sourceStacks k
  | .inr _ => []

theorem firstStacks_update (first second : FinTM2)
    (sourceStacks : ∀ k, List (first.Γ k))
    (k : first.K) (value : List (first.Γ k)) :
    firstStacks first second (Function.update sourceStacks k value) =
      Function.update (firstStacks first second sourceStacks)
        (.inl k) value := by
  classical
  funext j
  cases j with
  | inl j =>
      by_cases h : j = k
      · subst j
        simp [firstStacks]
      · simp [firstStacks, Function.update, h]
  | inr j =>
      simp [firstStacks, Function.update]

noncomputable def firstConfiguration
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (c : first.tm.Cfg) : (machine first second).Cfg where
  l := match c.l with
    | some label => some (.inl label)
    | none => some (.inr second.tm.main)
  var := (c.var, second.tm.initialState)
  stk := firstStacks first.tm second.tm c.stk

theorem liftFirstStmt_stepAux
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (q : Turing.TM2.Stmt first.tm.Γ first.tm.Λ first.tm.σ)
    (v : first.tm.σ)
    (sourceStacks : ∀ k, List (first.tm.Γ k)) :
    Turing.TM2.stepAux (liftFirstStmt first.tm second.tm q)
        (v, second.tm.initialState)
        (firstStacks first.tm second.tm sourceStacks) =
      firstConfiguration first second
        (Turing.TM2.stepAux q v sourceStacks) := by
  classical
  induction q generalizing v sourceStacks with
  | push k p q ih =>
      change
        Turing.TM2.stepAux (liftFirstStmt first.tm second.tm q)
            (v, second.tm.initialState)
            (Function.update (firstStacks first.tm second.tm sourceStacks)
              (.inl k) (p v :: sourceStacks k)) =
          firstConfiguration first second
            (Turing.TM2.stepAux q v
              (Function.update sourceStacks k (p v :: sourceStacks k)))
      rw [← firstStacks_update]
      exact ih (v := v)
        (sourceStacks := Function.update sourceStacks k
          (p v :: sourceStacks k))
  | peek k p q ih =>
      exact ih (v := p v (sourceStacks k).head?)
        (sourceStacks := sourceStacks)
  | pop k p q ih =>
      change
        Turing.TM2.stepAux (liftFirstStmt first.tm second.tm q)
            (p v (sourceStacks k).head?, second.tm.initialState)
            (Function.update (firstStacks first.tm second.tm sourceStacks)
              (.inl k) (sourceStacks k).tail) =
          firstConfiguration first second
            (Turing.TM2.stepAux q (p v (sourceStacks k).head?)
              (Function.update sourceStacks k (sourceStacks k).tail))
      rw [← firstStacks_update]
      exact ih (v := p v (sourceStacks k).head?)
        (sourceStacks := Function.update sourceStacks k
          (sourceStacks k).tail)
  | load p q ih =>
      exact ih (v := p v) (sourceStacks := sourceStacks)
  | branch p yes no ihYes ihNo =>
      cases hp : p v with
      | false =>
          simpa [liftFirstStmt, Turing.TM2.stepAux, hp] using
            ihNo (v := v) (sourceStacks := sourceStacks)
      | true =>
          simpa [liftFirstStmt, Turing.TM2.stepAux, hp] using
            ihYes (v := v) (sourceStacks := sourceStacks)
  | goto p => rfl
  | halt => rfl

theorem firstConfiguration_step
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (c c' : first.tm.Cfg)
    (h : first.tm.step c = some c') :
    (machine first second).step (firstConfiguration first second c) =
      some (firstConfiguration first second c') := by
  rcases c with ⟨l, v, sourceStacks⟩
  cases l with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some label =>
      change some (Turing.TM2.stepAux (first.tm.m label)
        v sourceStacks) = some c' at h
      have hc := Option.some.inj h
      subst c'
      change
        some (Turing.TM2.stepAux
          (liftFirstStmt first.tm second.tm (first.tm.m label))
          (v, second.tm.initialState)
          (firstStacks first.tm second.tm sourceStacks)) =
          some (firstConfiguration first second
            (Turing.TM2.stepAux (first.tm.m label) v sourceStacks))
      rw [liftFirstStmt_stepAux]
      rfl

noncomputable def firstConfiguration_evalsToInTime
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    {c c' : first.tm.Cfg} {budget : ℕ}
    (h : EvalsToInTime
      first.tm.step c (some c') budget) :
    EvalsToInTime (machine first second).step
      (firstConfiguration first second c)
      (some (firstConfiguration first second c')) budget :=
  evalsToInTime_map_of_step first.tm.step
    (machine first second).step (firstConfiguration first second)
    (firstConfiguration_step first second) h

theorem firstConfiguration_init
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (x : List Bool) :
    firstConfiguration first second
        (Turing.initList first.tm
          (List.map first.inputAlphabet.invFun (bitEncoding x))) =
      Turing.initList (machine first second)
        (List.map (auxiliary first second).inputAlphabet.invFun
          (bitEncoding x)) := by
  classical
  simp [firstConfiguration, Turing.initList, machine, auxiliary]
  congr 1
  funext k
  cases k with
  | inl k =>
      by_cases hk : k = first.tm.k₀
      · subst k
        simp [firstStacks] <;> rfl
      · simp [firstStacks, hk]
  | inr k =>
      simp [firstStacks]

noncomputable def secondStacks
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (sourceStacks : ∀ k, List (second.tm.Γ k)) :
    (k : Stack first.tm second.tm) →
      List (alphabet first.tm second.tm k)
  | .inl k =>
      if h : k = first.tm.k₁ then
        h.symm ▸
          List.map (second.inputAlphabet.trans first.outputAlphabet.symm)
            (sourceStacks second.tm.k₀)
      else []
  | .inr k => sourceStacks k.val

@[simp] theorem secondStacks_shared
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (sourceStacks : ∀ k, List (second.tm.Γ k)) :
    secondStacks first second sourceStacks (.inl first.tm.k₁) =
      List.map (second.inputAlphabet.trans first.outputAlphabet.symm)
        (sourceStacks second.tm.k₀) := by
  classical
  simp [secondStacks]

@[simp] theorem secondStacks_private
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (k : {k : second.tm.K // k ≠ second.tm.k₀}) :
    secondStacks first second sourceStacks (.inr k) =
      sourceStacks k.val := rfl

theorem secondStacks_shared_update
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (value : List (second.tm.Γ second.tm.k₀)) :
    secondStacks first second
        (Function.update sourceStacks second.tm.k₀ value) =
      Function.update (secondStacks first second sourceStacks)
        (.inl first.tm.k₁)
        (List.map (second.inputAlphabet.trans first.outputAlphabet.symm)
          value) := by
  classical
  funext j
  cases j with
  | inl j =>
      by_cases hj : j = first.tm.k₁
      · subst j
        simp [secondStacks]
      · simp [secondStacks, hj, Function.update]
  | inr j =>
      simp [secondStacks, Function.update, j.property]

theorem secondStacks_private_update
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (k : second.tm.K) (hk : k ≠ second.tm.k₀)
    (value : List (second.tm.Γ k)) :
    secondStacks first second (Function.update sourceStacks k value) =
      Function.update (secondStacks first second sourceStacks)
        (.inr ⟨k, hk⟩) value := by
  classical
  funext j
  cases j with
  | inl j =>
      by_cases hj : j = first.tm.k₁
      · subst j
        simp [secondStacks, Function.update, Ne.symm hk]
      · simp [secondStacks, hj, Function.update]
  | inr j =>
      rcases j with ⟨j, hj₀⟩
      by_cases hj : j = k
      · subst j
        simp [secondStacks]
      · simp [secondStacks, Function.update, hj]

noncomputable def secondConfiguration
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (c : second.tm.Cfg) : (machine first second).Cfg where
  l := c.l.map Sum.inr
  var := (first.tm.initialState, c.var)
  stk := secondStacks first second c.stk

theorem liftSecondStmt_stepAux
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (q : Turing.TM2.Stmt second.tm.Γ second.tm.Λ second.tm.σ)
    (v : second.tm.σ)
    (sourceStacks : ∀ k, List (second.tm.Γ k)) :
    Turing.TM2.stepAux (liftSecondStmt first second q)
        (first.tm.initialState, v)
        (secondStacks first second sourceStacks) =
      secondConfiguration first second
        (Turing.TM2.stepAux q v sourceStacks) := by
  classical
  induction q generalizing v sourceStacks with
  | push k p q ih =>
      by_cases hk : k = second.tm.k₀
      · subst k
        simp only [liftSecondStmt, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState, v)
              (Function.update (secondStacks first second sourceStacks)
                (.inl first.tm.k₁)
                ((second.inputAlphabet.trans first.outputAlphabet.symm)
                    (p v) ::
                  secondStacks first second sourceStacks
                    (.inl first.tm.k₁))) =
            secondConfiguration first second
              (Turing.TM2.stepAux q v
                (Function.update sourceStacks second.tm.k₀
                  (p v :: sourceStacks second.tm.k₀)))
        have hupdate :
            Function.update (secondStacks first second sourceStacks)
                (.inl first.tm.k₁)
                ((second.inputAlphabet.trans first.outputAlphabet.symm)
                    (p v) :: secondStacks first second sourceStacks
                      (.inl first.tm.k₁)) =
              secondStacks first second
                (Function.update sourceStacks second.tm.k₀
                  (p v :: sourceStacks second.tm.k₀)) := by
          simpa only [secondStacks_shared, List.map_cons] using
            (secondStacks_shared_update first second
              sourceStacks (p v :: sourceStacks second.tm.k₀)).symm
        rw [hupdate]
        exact ih (v := v) (sourceStacks := Function.update sourceStacks
          second.tm.k₀ (p v :: sourceStacks second.tm.k₀))
      · simp only [liftSecondStmt, dif_neg hk, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState, v)
              (Function.update (secondStacks first second sourceStacks)
                (.inr ⟨k, hk⟩)
                (p v :: secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩))) =
            secondConfiguration first second
              (Turing.TM2.stepAux q v
                (Function.update sourceStacks k (p v :: sourceStacks k)))
        rw [secondStacks_private,
          ← secondStacks_private_update first second sourceStacks k hk]
        exact ih (v := v) (sourceStacks := Function.update sourceStacks
          k (p v :: sourceStacks k))
  | peek k p q ih =>
      by_cases hk : k = second.tm.k₀
      · subst k
        have hhead :
            (secondStacks first second sourceStacks
              (.inl first.tm.k₁)).head?.map
                (first.outputAlphabet.trans second.inputAlphabet.symm) =
              (sourceStacks second.tm.k₀).head? := by
          rw [secondStacks_shared]
          cases h : sourceStacks second.tm.k₀ with
          | nil =>
              simp only [List.map_nil, List.head?_nil, Option.map_none]
          | cons a as =>
              simp only [List.map_cons, List.head?_cons,
                Option.map_some, Equiv.trans_apply,
                Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        simp only [liftSecondStmt, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v ((secondStacks first second sourceStacks
                  (.inl first.tm.k₁)).head?.map
                    (first.outputAlphabet.trans
                      second.inputAlphabet.symm)))
              (secondStacks first second sourceStacks) =
            secondConfiguration first second
              (Turing.TM2.stepAux q
                (p v (sourceStacks second.tm.k₀).head?) sourceStacks)
        rw [hhead]
        exact ih (v := p v (sourceStacks second.tm.k₀).head?)
          (sourceStacks := sourceStacks)
      · simp only [liftSecondStmt, dif_neg hk, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v (secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩)).head?)
              (secondStacks first second sourceStacks) =
            secondConfiguration first second
              (Turing.TM2.stepAux q (p v (sourceStacks k).head?)
                sourceStacks)
        rw [secondStacks_private]
        exact ih (v := p v (sourceStacks k).head?)
          (sourceStacks := sourceStacks)
  | pop k p q ih =>
      by_cases hk : k = second.tm.k₀
      · subst k
        have hhead :
            (secondStacks first second sourceStacks
              (.inl first.tm.k₁)).head?.map
                (first.outputAlphabet.trans second.inputAlphabet.symm) =
              (sourceStacks second.tm.k₀).head? := by
          rw [secondStacks_shared]
          cases h : sourceStacks second.tm.k₀ with
          | nil =>
              simp only [List.map_nil, List.head?_nil, Option.map_none]
          | cons a as =>
              simp only [List.map_cons, List.head?_cons,
                Option.map_some, Equiv.trans_apply,
                Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        simp only [liftSecondStmt, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v ((secondStacks first second sourceStacks
                  (.inl first.tm.k₁)).head?.map
                    (first.outputAlphabet.trans
                      second.inputAlphabet.symm)))
              (Function.update (secondStacks first second sourceStacks)
                (.inl first.tm.k₁)
                (secondStacks first second sourceStacks
                  (.inl first.tm.k₁)).tail) =
            secondConfiguration first second
              (Turing.TM2.stepAux q
                (p v (sourceStacks second.tm.k₀).head?)
                (Function.update sourceStacks second.tm.k₀
                  (sourceStacks second.tm.k₀).tail))
        have htail :
            (secondStacks first second sourceStacks
              (.inl first.tm.k₁)).tail =
              List.map (second.inputAlphabet.trans
                first.outputAlphabet.symm)
                (sourceStacks second.tm.k₀).tail := by
          rw [secondStacks_shared]
          exact List.map_tail.symm
        rw [hhead, htail, ← secondStacks_shared_update]
        exact ih (v := p v (sourceStacks second.tm.k₀).head?)
          (sourceStacks := Function.update sourceStacks second.tm.k₀
            (sourceStacks second.tm.k₀).tail)
      · simp only [liftSecondStmt, dif_neg hk, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v (secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩)).head?)
              (Function.update (secondStacks first second sourceStacks)
                (.inr ⟨k, hk⟩)
                (secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩)).tail) =
            secondConfiguration first second
              (Turing.TM2.stepAux q (p v (sourceStacks k).head?)
                (Function.update sourceStacks k
                  (sourceStacks k).tail))
        rw [secondStacks_private,
          ← secondStacks_private_update first second sourceStacks k hk]
        exact ih (v := p v (sourceStacks k).head?)
          (sourceStacks := Function.update sourceStacks k
            (sourceStacks k).tail)
  | load p q ih =>
      exact ih (v := p v) (sourceStacks := sourceStacks)
  | branch p yes no ihYes ihNo =>
      cases hp : p v with
      | false =>
          simpa [liftSecondStmt, Turing.TM2.stepAux, hp] using
            ihNo (v := v) (sourceStacks := sourceStacks)
      | true =>
          simpa [liftSecondStmt, Turing.TM2.stepAux, hp] using
            ihYes (v := v) (sourceStacks := sourceStacks)
  | goto p => rfl
  | halt => rfl

theorem secondConfiguration_step
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (c c' : second.tm.Cfg)
    (h : second.tm.step c = some c') :
    (machine first second).step (secondConfiguration first second c) =
      some (secondConfiguration first second c') := by
  rcases c with ⟨l, v, sourceStacks⟩
  cases l with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some label =>
      change some (Turing.TM2.stepAux (second.tm.m label)
        v sourceStacks) = some c' at h
      have hc := Option.some.inj h
      subst c'
      change
        some (Turing.TM2.stepAux
          (liftSecondStmt first second (second.tm.m label))
          (first.tm.initialState, v)
          (secondStacks first second sourceStacks)) =
          some (secondConfiguration first second
            (Turing.TM2.stepAux (second.tm.m label) v sourceStacks))
      rw [liftSecondStmt_stepAux]
      rfl

theorem phaseConfiguration
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (x : List Bool) :
    firstConfiguration first second
        (Turing.haltList first.tm
          (List.map first.outputAlphabet.invFun (bitEncoding (f x)))) =
      secondConfiguration first second
        (Turing.initList second.tm
          (List.map second.inputAlphabet.invFun (bitEncoding (f x)))) := by
  classical
  simp [firstConfiguration, secondConfiguration,
    Turing.initList, Turing.haltList, machine]
  congr 1
  funext k
  cases k with
  | inl k =>
      by_cases hk : k = first.tm.k₁
      · subst k
        simp [firstStacks, secondStacks, bitEncoding, List.map_map]
      · simp [firstStacks, secondStacks, hk]
  | inr k =>
      simp [firstStacks, secondStacks, k.property]

@[simp] theorem haltList_stk_self
    (tm : Turing.FinTM2) (xs : List (tm.Γ tm.k₁)) :
    (Turing.haltList tm xs).stk tm.k₁ = xs := by
  classical
  simp [Turing.haltList]

theorem haltList_stk_of_ne
    (tm : Turing.FinTM2) (xs : List (tm.Γ tm.k₁))
    (j : tm.K) (hj : j ≠ tm.k₁) :
    (Turing.haltList tm xs).stk j = [] := by
  classical
  simp [Turing.haltList, hj]

theorem secondStacks_secondStack
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (k : second.tm.K) :
    secondStacks first second sourceStacks
        (secondStack first.tm second.tm k) =
      List.map (secondAlphabetEquiv first second k) (sourceStacks k) := by
  classical
  cases hdec : second.tm.decidableEqK k second.tm.k₀ with
  | isTrue hk =>
      subst k
      unfold secondAlphabetEquiv secondStack
      rw! (castMode := .all) [hdec]
      simp [secondStacks]
  | isFalse hk =>
      unfold secondAlphabetEquiv secondStack
      rw! (castMode := .all) [hdec]
      simp [secondStacks, hk]

theorem secondConfiguration_halt
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    (y : List Bool) :
    secondConfiguration first second
        (Turing.haltList second.tm
          (List.map second.outputAlphabet.invFun (bitEncoding y))) =
      Turing.haltList (machine first second)
        (List.map (auxiliary first second).outputAlphabet.invFun
          (bitEncoding y)) := by
  classical
  change
    (⟨none, (first.tm.initialState, second.tm.initialState),
      secondStacks first second
        (Turing.haltList second.tm
          (List.map second.outputAlphabet.invFun (bitEncoding y))).stk⟩ :
      (machine first second).Cfg) =
    (⟨none, (first.tm.initialState, second.tm.initialState),
      (Turing.haltList (machine first second)
        (List.map (auxiliary first second).outputAlphabet.invFun
          (bitEncoding y))).stk⟩ : (machine first second).Cfg)
  congr 1
  funext j
  by_cases hj : j = (machine first second).k₁
  · subst j
    rw [haltList_stk_self]
    change
      secondStacks first second
          (Turing.haltList second.tm
            (List.map second.outputAlphabet.invFun (bitEncoding y))).stk
          (secondStack first.tm second.tm second.tm.k₁) =
        List.map
          ((secondAlphabetEquiv first second second.tm.k₁).symm.trans
            second.outputAlphabet).invFun (bitEncoding y)
    rw [secondStacks_secondStack, haltList_stk_self]
    simp [List.map_map]
  · erw [haltList_stk_of_ne (machine first second) _ j hj]
    cases j with
    | inl j =>
        by_cases hshared : j = first.tm.k₁
        · subst j
          rw [secondStacks_shared]
          have hinput : second.tm.k₀ ≠ second.tm.k₁ := by
            intro h
            apply hj
            change Sum.inl first.tm.k₁ =
              secondStack first.tm second.tm second.tm.k₁
            simp [secondStack, h.symm]
          rw [haltList_stk_of_ne _ _ _ hinput, List.map_nil]
          rfl
        · simp [secondStacks, hshared]
          rfl
    | inr j =>
        rw [secondStacks_private]
        have hout : j.val ≠ second.tm.k₁ := by
          intro h
          have hprivate : second.tm.k₁ ≠ second.tm.k₀ := by
            intro hinput
            exact j.property (h.trans hinput)
          apply hj
          change Sum.inr j = secondStack first.tm second.tm second.tm.k₁
          simp [secondStack, hprivate, Subtype.ext_iff, h]
        exact haltList_stk_of_ne _ _ _ hout

noncomputable def computableInPolyTimeOfSeam
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g)
    :
    BitTM (g ∘ f) where
  toTM2ComputableAux := auxiliary first second
  time := compositeTimePolynomial first second
  outputsFun := by
    intro x
    have hfirst := firstConfiguration_evalsToInTime
      first second (first.outputsFun x)
    rw [firstConfiguration_init first second x,
      phaseConfiguration first second x] at hfirst
    have hsecond := evalsToInTime_map_of_step
      second.tm.step (machine first second).step
      (secondConfiguration first second)
      (secondConfiguration_step first second)
      (second.outputsFun (f x))
    rw [secondConfiguration_halt first second (g (f x))] at hsecond
    have hboth := EvalsToInTime.trans (machine first second).step
      (first.time.eval x.length)
      (second.time.eval (f x).length)
      _ _ _ hfirst hsecond
    have hbudget :
        second.time.eval (f x).length + first.time.eval x.length ≤
          (compositeTimePolynomial first second).eval x.length := by
      simpa [Nat.add_comm] using
        compositeTimePolynomial_bounds first second x
    exact {
      steps := hboth.steps
      evals_in_steps := hboth.evals_in_steps
      steps_le_m := hboth.steps_le_m.trans hbudget
    }

noncomputable def computableInPolyTime
    {f g : List Bool → List Bool}
    (first : BitTM f)
    (second : BitTM g) :
    BitTM (g ∘ f) :=
  computableInPolyTimeOfSeam first second

end TMComposition

end Problem18TM2Composition20260930
end
end

-- Module 275/1686: Mathproof.Meta.Problem18EncodedTMComposition20261001
-- End of third-party portion.
section
/-! Generalized actual sequential TM2 compiler. The operational proof is reused
from the independently audited Bool-specialized compiler, with input, intermediate,
and output encodings made explicit. No completion of mathlib's proof-wanted
composition declaration is assumed. -/
noncomputable section
open StateTransition (EvalsToInTime)
namespace Mathproof.Problem18EncodedTMComposition20261001
variable {In Mid Out Ain Amid Aout : Type}
variable {encIn : In→List Ain} {encMid : Mid→List Amid} {encOut : Out→List Aout}

abbrev EncodedTM (ea : In→List Ain) (eb : Mid→List Amid) (f : In→Mid) :=
  Turing.TM2ComputableInPolyTime ea eb f

namespace TMComposition
open Turing
open Problem18TM2Composition20260930.TMComposition

theorem polynomialComputer_output_length_le
    {f : In→Mid}
    (first : EncodedTM encIn encMid f)
    (x : In) :
    (encMid (f x)).length ≤
      (encIn x).length + first.time.eval (encIn x).length * maxPushPerStep first.tm := by
  have h := outputsInTime_length_le first.tm
    (List.map first.inputAlphabet.invFun (encIn x))
    (List.map first.outputAlphabet.invFun (encMid (f x)))
    (first.time.eval (encIn x).length)
    (first.outputsFun x)
  simpa only [List.length_map] using h

noncomputable def outputLengthPolynomial
    {f : In→Mid}
    (first : EncodedTM encIn encMid f) :
    Polynomial ℕ :=
  Polynomial.X + Polynomial.C (maxPushPerStep first.tm) * first.time

theorem outputLengthPolynomial_bounds
    {f : In→Mid}
    (first : EncodedTM encIn encMid f)
    (x : In) :
    (encMid (f x)).length ≤ (outputLengthPolynomial first).eval (encIn x).length := by
  simpa [outputLengthPolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Nat.mul_comm] using polynomialComputer_output_length_le first x

noncomputable def compositeTimePolynomial
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g) :
    Polynomial ℕ :=
  first.time + second.time.comp (outputLengthPolynomial first)

theorem compositeTimePolynomial_bounds
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (x : In) :
    first.time.eval (encIn x).length + second.time.eval (encMid (f x)).length ≤
      (compositeTimePolynomial first second).eval (encIn x).length := by
  have hmiddle := outputLengthPolynomial_bounds first x
  have hsecond := natPolynomial_eval_monotone second.time hmiddle
  simpa [compositeTimePolynomial, Polynomial.eval_add,
    Polynomial.eval_comp] using
      Nat.add_le_add_left hsecond (first.time.eval (encIn x).length)

noncomputable def secondStack (first second : FinTM2) (k : second.K) :
    Stack first second :=
  if h : k = second.k₀ then .inl first.k₁ else .inr ⟨k, h⟩

noncomputable def secondAlphabetEquiv
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (k : second.tm.K) :
    second.tm.Γ k ≃
      alphabet first.tm second.tm (secondStack first.tm second.tm k) := by
  classical
  unfold secondStack
  split_ifs with h
  · subst k
    exact second.inputAlphabet.trans first.outputAlphabet.symm
  · exact Equiv.refl (second.tm.Γ k)

def liftFirstStmt (first second : FinTM2) :
    Turing.TM2.Stmt first.Γ first.Λ first.σ →
      Turing.TM2.Stmt (alphabet first second)
        (Label first second) (InternalState first second)
  | .push k f q =>
      .push (.inl k) (fun s => f s.1) (liftFirstStmt first second q)
  | .peek k f q =>
      .peek (.inl k) (fun s x => (f s.1 x, s.2))
        (liftFirstStmt first second q)
  | .pop k f q =>
      .pop (.inl k) (fun s x => (f s.1 x, s.2))
        (liftFirstStmt first second q)
  | .load f q =>
      .load (fun s => (f s.1, s.2)) (liftFirstStmt first second q)
  | .branch f yes no =>
      .branch (fun s => f s.1)
        (liftFirstStmt first second yes) (liftFirstStmt first second no)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr second.main)

noncomputable def liftSecondStmt
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g) :
    Turing.TM2.Stmt second.tm.Γ second.tm.Λ second.tm.σ →
      Turing.TM2.Stmt (alphabet first.tm second.tm)
        (Label first.tm second.tm) (InternalState first.tm second.tm)
  | .push k p q => by
      classical
      by_cases hk : k = second.tm.k₀
      · subst k
        exact .push (.inl first.tm.k₁)
          (fun s => (second.inputAlphabet.trans first.outputAlphabet.symm)
            (p s.2))
          (liftSecondStmt first second q)
      · exact .push (.inr ⟨k, hk⟩) (fun s => p s.2)
          (liftSecondStmt first second q)
  | .peek k p q => by
      classical
      by_cases hk : k = second.tm.k₀
      · subst k
        exact .peek (.inl first.tm.k₁)
          (fun s x => (s.1, p s.2
            (x.map (first.outputAlphabet.trans second.inputAlphabet.symm))))
          (liftSecondStmt first second q)
      · exact .peek (.inr ⟨k, hk⟩)
          (fun s x => (s.1, p s.2 x))
          (liftSecondStmt first second q)
  | .pop k p q => by
      classical
      by_cases hk : k = second.tm.k₀
      · subst k
        exact .pop (.inl first.tm.k₁)
          (fun s x => (s.1, p s.2
            (x.map (first.outputAlphabet.trans second.inputAlphabet.symm))))
          (liftSecondStmt first second q)
      · exact .pop (.inr ⟨k, hk⟩)
          (fun s x => (s.1, p s.2 x))
          (liftSecondStmt first second q)
  | .load p q =>
      .load (fun s => (s.1, p s.2)) (liftSecondStmt first second q)
  | .branch p yes no =>
      .branch (fun s => p s.2)
        (liftSecondStmt first second yes) (liftSecondStmt first second no)
  | .goto p => .goto (fun s => .inr (p s.2))
  | .halt => .halt

noncomputable def machine
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g) :
    Turing.FinTM2 := by
  classical
  letI : Fintype first.tm.K := first.tm.kFin
  letI : Fintype second.tm.K := second.tm.kFin
  letI : Fintype first.tm.Λ := first.tm.ΛFin
  letI : Fintype second.tm.Λ := second.tm.ΛFin
  letI : Fintype first.tm.σ := first.tm.σFin
  letI : Fintype second.tm.σ := second.tm.σFin
  letI : Fintype (first.tm.Γ first.tm.k₀) := first.tm.Γk₀Fin
  letI : Fintype
      (alphabet first.tm second.tm (.inl first.tm.k₀)) :=
    first.tm.Γk₀Fin
  exact {
    K := Stack first.tm second.tm
    k₀ := .inl first.tm.k₀
    k₁ := secondStack first.tm second.tm second.tm.k₁
    Γ := alphabet first.tm second.tm
    Λ := Label first.tm second.tm
    main := .inl first.tm.main
    σ := InternalState first.tm second.tm
    initialState := (first.tm.initialState, second.tm.initialState)
    m := fun
      | .inl label => liftFirstStmt first.tm second.tm (first.tm.m label)
      | .inr label => liftSecondStmt first second (second.tm.m label)
  }

noncomputable def auxiliary
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g) :
    Turing.TM2ComputableAux Ain Aout where
  tm := machine first second
  inputAlphabet := first.inputAlphabet
  outputAlphabet :=
    (secondAlphabetEquiv first second second.tm.k₁).symm.trans
      second.outputAlphabet

def firstStacks (first second : FinTM2)
    (sourceStacks : ∀ k, List (first.Γ k)) :
    (k : Stack first second) → List (alphabet first second k)
  | .inl k => sourceStacks k
  | .inr _ => []

theorem firstStacks_update (first second : FinTM2)
    (sourceStacks : ∀ k, List (first.Γ k))
    (k : first.K) (value : List (first.Γ k)) :
    firstStacks first second (Function.update sourceStacks k value) =
      Function.update (firstStacks first second sourceStacks)
        (.inl k) value := by
  classical
  funext j
  cases j with
  | inl j =>
      by_cases h : j = k
      · subst j
        simp [firstStacks]
      · simp [firstStacks, Function.update, h]
  | inr j =>
      simp [firstStacks, Function.update]

noncomputable def firstConfiguration
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (c : first.tm.Cfg) : (machine first second).Cfg where
  l := match c.l with
    | some label => some (.inl label)
    | none => some (.inr second.tm.main)
  var := (c.var, second.tm.initialState)
  stk := firstStacks first.tm second.tm c.stk

theorem liftFirstStmt_stepAux
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (q : Turing.TM2.Stmt first.tm.Γ first.tm.Λ first.tm.σ)
    (v : first.tm.σ)
    (sourceStacks : ∀ k, List (first.tm.Γ k)) :
    Turing.TM2.stepAux (liftFirstStmt first.tm second.tm q)
        (v, second.tm.initialState)
        (firstStacks first.tm second.tm sourceStacks) =
      firstConfiguration first second
        (Turing.TM2.stepAux q v sourceStacks) := by
  classical
  induction q generalizing v sourceStacks with
  | push k p q ih =>
      change
        Turing.TM2.stepAux (liftFirstStmt first.tm second.tm q)
            (v, second.tm.initialState)
            (Function.update (firstStacks first.tm second.tm sourceStacks)
              (.inl k) (p v :: sourceStacks k)) =
          firstConfiguration first second
            (Turing.TM2.stepAux q v
              (Function.update sourceStacks k (p v :: sourceStacks k)))
      rw [← firstStacks_update]
      exact ih (v := v)
        (sourceStacks := Function.update sourceStacks k
          (p v :: sourceStacks k))
  | peek k p q ih =>
      exact ih (v := p v (sourceStacks k).head?)
        (sourceStacks := sourceStacks)
  | pop k p q ih =>
      change
        Turing.TM2.stepAux (liftFirstStmt first.tm second.tm q)
            (p v (sourceStacks k).head?, second.tm.initialState)
            (Function.update (firstStacks first.tm second.tm sourceStacks)
              (.inl k) (sourceStacks k).tail) =
          firstConfiguration first second
            (Turing.TM2.stepAux q (p v (sourceStacks k).head?)
              (Function.update sourceStacks k (sourceStacks k).tail))
      rw [← firstStacks_update]
      exact ih (v := p v (sourceStacks k).head?)
        (sourceStacks := Function.update sourceStacks k
          (sourceStacks k).tail)
  | load p q ih =>
      exact ih (v := p v) (sourceStacks := sourceStacks)
  | branch p yes no ihYes ihNo =>
      cases hp : p v with
      | false =>
          simpa [liftFirstStmt, Turing.TM2.stepAux, hp] using
            ihNo (v := v) (sourceStacks := sourceStacks)
      | true =>
          simpa [liftFirstStmt, Turing.TM2.stepAux, hp] using
            ihYes (v := v) (sourceStacks := sourceStacks)
  | goto p => rfl
  | halt => rfl

theorem firstConfiguration_step
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (c c' : first.tm.Cfg)
    (h : first.tm.step c = some c') :
    (machine first second).step (firstConfiguration first second c) =
      some (firstConfiguration first second c') := by
  rcases c with ⟨l, v, sourceStacks⟩
  cases l with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some label =>
      change some (Turing.TM2.stepAux (first.tm.m label)
        v sourceStacks) = some c' at h
      have hc := Option.some.inj h
      subst c'
      change
        some (Turing.TM2.stepAux
          (liftFirstStmt first.tm second.tm (first.tm.m label))
          (v, second.tm.initialState)
          (firstStacks first.tm second.tm sourceStacks)) =
          some (firstConfiguration first second
            (Turing.TM2.stepAux (first.tm.m label) v sourceStacks))
      rw [liftFirstStmt_stepAux]
      rfl

noncomputable def firstConfiguration_evalsToInTime
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    {c c' : first.tm.Cfg} {budget : ℕ}
    (h : EvalsToInTime
      first.tm.step c (some c') budget) :
    EvalsToInTime (machine first second).step
      (firstConfiguration first second c)
      (some (firstConfiguration first second c')) budget :=
  evalsToInTime_map_of_step first.tm.step
    (machine first second).step (firstConfiguration first second)
    (firstConfiguration_step first second) h

theorem firstConfiguration_init
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (x : In) :
    firstConfiguration first second
        (Turing.initList first.tm
          (List.map first.inputAlphabet.invFun (encIn x))) =
      Turing.initList (machine first second)
        (List.map (auxiliary first second).inputAlphabet.invFun
          (encIn x)) := by
  classical
  simp [firstConfiguration, Turing.initList, machine, auxiliary]
  congr 1
  funext k
  cases k with
  | inl k =>
      by_cases hk : k = first.tm.k₀
      · subst k
        simp [firstStacks] <;> rfl
      · simp [firstStacks, hk]
  | inr k =>
      simp [firstStacks]

noncomputable def secondStacks
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (sourceStacks : ∀ k, List (second.tm.Γ k)) :
    (k : Stack first.tm second.tm) →
      List (alphabet first.tm second.tm k)
  | .inl k =>
      if h : k = first.tm.k₁ then
        h.symm ▸
          List.map (second.inputAlphabet.trans first.outputAlphabet.symm)
            (sourceStacks second.tm.k₀)
      else []
  | .inr k => sourceStacks k.val

@[simp] theorem secondStacks_shared
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (sourceStacks : ∀ k, List (second.tm.Γ k)) :
    secondStacks first second sourceStacks (.inl first.tm.k₁) =
      List.map (second.inputAlphabet.trans first.outputAlphabet.symm)
        (sourceStacks second.tm.k₀) := by
  classical
  simp [secondStacks]

@[simp] theorem secondStacks_private
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (k : {k : second.tm.K // k ≠ second.tm.k₀}) :
    secondStacks first second sourceStacks (.inr k) =
      sourceStacks k.val := rfl

theorem secondStacks_shared_update
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (value : List (second.tm.Γ second.tm.k₀)) :
    secondStacks first second
        (Function.update sourceStacks second.tm.k₀ value) =
      Function.update (secondStacks first second sourceStacks)
        (.inl first.tm.k₁)
        (List.map (second.inputAlphabet.trans first.outputAlphabet.symm)
          value) := by
  classical
  funext j
  cases j with
  | inl j =>
      by_cases hj : j = first.tm.k₁
      · subst j
        simp [secondStacks]
      · simp [secondStacks, hj, Function.update]
  | inr j =>
      simp [secondStacks, Function.update, j.property]

theorem secondStacks_private_update
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (k : second.tm.K) (hk : k ≠ second.tm.k₀)
    (value : List (second.tm.Γ k)) :
    secondStacks first second (Function.update sourceStacks k value) =
      Function.update (secondStacks first second sourceStacks)
        (.inr ⟨k, hk⟩) value := by
  classical
  funext j
  cases j with
  | inl j =>
      by_cases hj : j = first.tm.k₁
      · subst j
        simp [secondStacks, Function.update, Ne.symm hk]
      · simp [secondStacks, hj, Function.update]
  | inr j =>
      rcases j with ⟨j, hj₀⟩
      by_cases hj : j = k
      · subst j
        simp [secondStacks]
      · simp [secondStacks, Function.update, hj]

noncomputable def secondConfiguration
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (c : second.tm.Cfg) : (machine first second).Cfg where
  l := c.l.map Sum.inr
  var := (first.tm.initialState, c.var)
  stk := secondStacks first second c.stk

theorem liftSecondStmt_stepAux
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (q : Turing.TM2.Stmt second.tm.Γ second.tm.Λ second.tm.σ)
    (v : second.tm.σ)
    (sourceStacks : ∀ k, List (second.tm.Γ k)) :
    Turing.TM2.stepAux (liftSecondStmt first second q)
        (first.tm.initialState, v)
        (secondStacks first second sourceStacks) =
      secondConfiguration first second
        (Turing.TM2.stepAux q v sourceStacks) := by
  classical
  induction q generalizing v sourceStacks with
  | push k p q ih =>
      by_cases hk : k = second.tm.k₀
      · subst k
        simp only [liftSecondStmt, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState, v)
              (Function.update (secondStacks first second sourceStacks)
                (.inl first.tm.k₁)
                ((second.inputAlphabet.trans first.outputAlphabet.symm)
                    (p v) ::
                  secondStacks first second sourceStacks
                    (.inl first.tm.k₁))) =
            secondConfiguration first second
              (Turing.TM2.stepAux q v
                (Function.update sourceStacks second.tm.k₀
                  (p v :: sourceStacks second.tm.k₀)))
        have hupdate :
            Function.update (secondStacks first second sourceStacks)
                (.inl first.tm.k₁)
                ((second.inputAlphabet.trans first.outputAlphabet.symm)
                    (p v) :: secondStacks first second sourceStacks
                      (.inl first.tm.k₁)) =
              secondStacks first second
                (Function.update sourceStacks second.tm.k₀
                  (p v :: sourceStacks second.tm.k₀)) := by
          simpa only [secondStacks_shared, List.map_cons] using
            (secondStacks_shared_update first second
              sourceStacks (p v :: sourceStacks second.tm.k₀)).symm
        rw [hupdate]
        exact ih (v := v) (sourceStacks := Function.update sourceStacks
          second.tm.k₀ (p v :: sourceStacks second.tm.k₀))
      · simp only [liftSecondStmt, dif_neg hk, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState, v)
              (Function.update (secondStacks first second sourceStacks)
                (.inr ⟨k, hk⟩)
                (p v :: secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩))) =
            secondConfiguration first second
              (Turing.TM2.stepAux q v
                (Function.update sourceStacks k (p v :: sourceStacks k)))
        rw [secondStacks_private,
          ← secondStacks_private_update first second sourceStacks k hk]
        exact ih (v := v) (sourceStacks := Function.update sourceStacks
          k (p v :: sourceStacks k))
  | peek k p q ih =>
      by_cases hk : k = second.tm.k₀
      · subst k
        have hhead :
            (secondStacks first second sourceStacks
              (.inl first.tm.k₁)).head?.map
                (first.outputAlphabet.trans second.inputAlphabet.symm) =
              (sourceStacks second.tm.k₀).head? := by
          rw [secondStacks_shared]
          cases h : sourceStacks second.tm.k₀ with
          | nil =>
              simp only [List.map_nil, List.head?_nil, Option.map_none]
          | cons a as =>
              simp only [List.map_cons, List.head?_cons,
                Option.map_some, Equiv.trans_apply,
                Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        simp only [liftSecondStmt, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v ((secondStacks first second sourceStacks
                  (.inl first.tm.k₁)).head?.map
                    (first.outputAlphabet.trans
                      second.inputAlphabet.symm)))
              (secondStacks first second sourceStacks) =
            secondConfiguration first second
              (Turing.TM2.stepAux q
                (p v (sourceStacks second.tm.k₀).head?) sourceStacks)
        rw [hhead]
        exact ih (v := p v (sourceStacks second.tm.k₀).head?)
          (sourceStacks := sourceStacks)
      · simp only [liftSecondStmt, dif_neg hk, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v (secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩)).head?)
              (secondStacks first second sourceStacks) =
            secondConfiguration first second
              (Turing.TM2.stepAux q (p v (sourceStacks k).head?)
                sourceStacks)
        rw [secondStacks_private]
        exact ih (v := p v (sourceStacks k).head?)
          (sourceStacks := sourceStacks)
  | pop k p q ih =>
      by_cases hk : k = second.tm.k₀
      · subst k
        have hhead :
            (secondStacks first second sourceStacks
              (.inl first.tm.k₁)).head?.map
                (first.outputAlphabet.trans second.inputAlphabet.symm) =
              (sourceStacks second.tm.k₀).head? := by
          rw [secondStacks_shared]
          cases h : sourceStacks second.tm.k₀ with
          | nil =>
              simp only [List.map_nil, List.head?_nil, Option.map_none]
          | cons a as =>
              simp only [List.map_cons, List.head?_cons,
                Option.map_some, Equiv.trans_apply,
                Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        simp only [liftSecondStmt, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v ((secondStacks first second sourceStacks
                  (.inl first.tm.k₁)).head?.map
                    (first.outputAlphabet.trans
                      second.inputAlphabet.symm)))
              (Function.update (secondStacks first second sourceStacks)
                (.inl first.tm.k₁)
                (secondStacks first second sourceStacks
                  (.inl first.tm.k₁)).tail) =
            secondConfiguration first second
              (Turing.TM2.stepAux q
                (p v (sourceStacks second.tm.k₀).head?)
                (Function.update sourceStacks second.tm.k₀
                  (sourceStacks second.tm.k₀).tail))
        have htail :
            (secondStacks first second sourceStacks
              (.inl first.tm.k₁)).tail =
              List.map (second.inputAlphabet.trans
                first.outputAlphabet.symm)
                (sourceStacks second.tm.k₀).tail := by
          rw [secondStacks_shared]
          exact List.map_tail.symm
        rw [hhead, htail, ← secondStacks_shared_update]
        exact ih (v := p v (sourceStacks second.tm.k₀).head?)
          (sourceStacks := Function.update sourceStacks second.tm.k₀
            (sourceStacks second.tm.k₀).tail)
      · simp only [liftSecondStmt, dif_neg hk, Turing.TM2.stepAux]
        change
          Turing.TM2.stepAux (liftSecondStmt first second q)
              (first.tm.initialState,
                p v (secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩)).head?)
              (Function.update (secondStacks first second sourceStacks)
                (.inr ⟨k, hk⟩)
                (secondStacks first second sourceStacks
                  (.inr ⟨k, hk⟩)).tail) =
            secondConfiguration first second
              (Turing.TM2.stepAux q (p v (sourceStacks k).head?)
                (Function.update sourceStacks k
                  (sourceStacks k).tail))
        rw [secondStacks_private,
          ← secondStacks_private_update first second sourceStacks k hk]
        exact ih (v := p v (sourceStacks k).head?)
          (sourceStacks := Function.update sourceStacks k
            (sourceStacks k).tail)
  | load p q ih =>
      exact ih (v := p v) (sourceStacks := sourceStacks)
  | branch p yes no ihYes ihNo =>
      cases hp : p v with
      | false =>
          simpa [liftSecondStmt, Turing.TM2.stepAux, hp] using
            ihNo (v := v) (sourceStacks := sourceStacks)
      | true =>
          simpa [liftSecondStmt, Turing.TM2.stepAux, hp] using
            ihYes (v := v) (sourceStacks := sourceStacks)
  | goto p => rfl
  | halt => rfl

theorem secondConfiguration_step
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (c c' : second.tm.Cfg)
    (h : second.tm.step c = some c') :
    (machine first second).step (secondConfiguration first second c) =
      some (secondConfiguration first second c') := by
  rcases c with ⟨l, v, sourceStacks⟩
  cases l with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at h
  | some label =>
      change some (Turing.TM2.stepAux (second.tm.m label)
        v sourceStacks) = some c' at h
      have hc := Option.some.inj h
      subst c'
      change
        some (Turing.TM2.stepAux
          (liftSecondStmt first second (second.tm.m label))
          (first.tm.initialState, v)
          (secondStacks first second sourceStacks)) =
          some (secondConfiguration first second
            (Turing.TM2.stepAux (second.tm.m label) v sourceStacks))
      rw [liftSecondStmt_stepAux]
      rfl

theorem phaseConfiguration
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (x : In) :
    firstConfiguration first second
        (Turing.haltList first.tm
          (List.map first.outputAlphabet.invFun (encMid (f x)))) =
      secondConfiguration first second
        (Turing.initList second.tm
          (List.map second.inputAlphabet.invFun (encMid (f x)))) := by
  classical
  simp [firstConfiguration, secondConfiguration,
    Turing.initList, Turing.haltList, machine]
  congr 1
  funext k
  cases k with
  | inl k =>
      by_cases hk : k = first.tm.k₁
      · subst k
        simp [firstStacks, secondStacks, List.map_map]
      · simp [firstStacks, secondStacks, hk]
  | inr k =>
      simp [firstStacks, secondStacks, k.property]

@[simp] theorem haltList_stk_self
    (tm : Turing.FinTM2) (xs : List (tm.Γ tm.k₁)) :
    (Turing.haltList tm xs).stk tm.k₁ = xs := by
  classical
  simp [Turing.haltList]

theorem haltList_stk_of_ne
    (tm : Turing.FinTM2) (xs : List (tm.Γ tm.k₁))
    (j : tm.K) (hj : j ≠ tm.k₁) :
    (Turing.haltList tm xs).stk j = [] := by
  classical
  simp [Turing.haltList, hj]

theorem secondStacks_secondStack
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (sourceStacks : ∀ k, List (second.tm.Γ k))
    (k : second.tm.K) :
    secondStacks first second sourceStacks
        (secondStack first.tm second.tm k) =
      List.map (secondAlphabetEquiv first second k) (sourceStacks k) := by
  classical
  cases hdec : second.tm.decidableEqK k second.tm.k₀ with
  | isTrue hk =>
      subst k
      unfold secondAlphabetEquiv secondStack
      rw! (castMode := .all) [hdec]
      simp [secondStacks]
  | isFalse hk =>
      unfold secondAlphabetEquiv secondStack
      rw! (castMode := .all) [hdec]
      simp [secondStacks, hk]

theorem secondConfiguration_halt
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    (y : Out) :
    secondConfiguration first second
        (Turing.haltList second.tm
          (List.map second.outputAlphabet.invFun (encOut y))) =
      Turing.haltList (machine first second)
        (List.map (auxiliary first second).outputAlphabet.invFun
          (encOut y)) := by
  classical
  change
    (⟨none, (first.tm.initialState, second.tm.initialState),
      secondStacks first second
        (Turing.haltList second.tm
          (List.map second.outputAlphabet.invFun (encOut y))).stk⟩ :
      (machine first second).Cfg) =
    (⟨none, (first.tm.initialState, second.tm.initialState),
      (Turing.haltList (machine first second)
        (List.map (auxiliary first second).outputAlphabet.invFun
          (encOut y))).stk⟩ : (machine first second).Cfg)
  congr 1
  funext j
  by_cases hj : j = (machine first second).k₁
  · subst j
    rw [haltList_stk_self]
    change
      secondStacks first second
          (Turing.haltList second.tm
            (List.map second.outputAlphabet.invFun (encOut y))).stk
          (secondStack first.tm second.tm second.tm.k₁) =
        List.map
          ((secondAlphabetEquiv first second second.tm.k₁).symm.trans
            second.outputAlphabet).invFun (encOut y)
    rw [secondStacks_secondStack, haltList_stk_self]
    simp [List.map_map]
  · erw [haltList_stk_of_ne (machine first second) _ j hj]
    cases j with
    | inl j =>
        by_cases hshared : j = first.tm.k₁
        · subst j
          rw [secondStacks_shared]
          have hinput : second.tm.k₀ ≠ second.tm.k₁ := by
            intro h
            apply hj
            change Sum.inl first.tm.k₁ =
              secondStack first.tm second.tm second.tm.k₁
            simp [secondStack, h.symm]
          rw [haltList_stk_of_ne _ _ _ hinput, List.map_nil]
          rfl
        · simp [secondStacks, hshared]
          rfl
    | inr j =>
        rw [secondStacks_private]
        have hout : j.val ≠ second.tm.k₁ := by
          intro h
          have hprivate : second.tm.k₁ ≠ second.tm.k₀ := by
            intro hinput
            exact j.property (h.trans hinput)
          apply hj
          change Sum.inr j = secondStack first.tm second.tm second.tm.k₁
          simp [secondStack, hprivate, Subtype.ext_iff, h]
        exact haltList_stk_of_ne _ _ _ hout

noncomputable def computableInPolyTimeOfSeam
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g)
    :
    EncodedTM encIn encOut (g ∘ f) where
  toTM2ComputableAux := auxiliary first second
  time := compositeTimePolynomial first second
  outputsFun := by
    intro x
    have hfirst := firstConfiguration_evalsToInTime
      first second (first.outputsFun x)
    rw [firstConfiguration_init first second x,
      phaseConfiguration first second x] at hfirst
    have hsecond := evalsToInTime_map_of_step
      second.tm.step (machine first second).step
      (secondConfiguration first second)
      (secondConfiguration_step first second)
      (second.outputsFun (f x))
    rw [secondConfiguration_halt first second (g (f x))] at hsecond
    have hboth := EvalsToInTime.trans (machine first second).step
      (first.time.eval (encIn x).length)
      (second.time.eval (encMid (f x)).length)
      _ _ _ hfirst hsecond
    have hbudget :
        second.time.eval (encMid (f x)).length + first.time.eval (encIn x).length ≤
          (compositeTimePolynomial first second).eval (encIn x).length := by
      simpa [Nat.add_comm] using
        compositeTimePolynomial_bounds first second x
    exact {
      steps := hboth.steps
      evals_in_steps := hboth.evals_in_steps
      steps_le_m := hboth.steps_le_m.trans hbudget
    }

noncomputable def computableInPolyTime
    {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f)
    (second : EncodedTM encMid encOut g) :
    EncodedTM encIn encOut (g ∘ f) :=
  computableInPolyTimeOfSeam first second

end TMComposition

/-- The concrete sequential compiler preserves finiteness of every work alphabet. -/
theorem composition_finite {f : In→Mid} {g : Mid→Out}
    (first : EncodedTM encIn encMid f) (second : EncodedTM encMid encOut g)
    (hf : ∀k,Finite (first.tm.Γ k)) (hg : ∀k,Finite (second.tm.Γ k))
    (k : (TMComposition.computableInPolyTime first second).tm.K) :
    Finite ((TMComposition.computableInPolyTime first second).tm.Γ k) := by
  change Finite (Problem18TM2Composition20260930.TMComposition.alphabet first.tm second.tm k)
  cases k with
  | inl k => exact hf k
  | inr k => exact hg k.val

end Mathproof.Problem18EncodedTMComposition20261001
end
end

-- Module 276/1686: Mathproof.Meta.Problem18RootParserSemantics20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootParserSemantics20261001
open Problem18RootParser20261001 Problem18RootGuardedWordParser20261001
open Problem18RootRetainedHeaderIMP20261001
open Problem18GuardedTransducer20261001 Turing
open Problem18EncodedTMComposition20261001

/-- Total parser output: the complete valid word sequence, or empty on rejection. -/
def checkedWords (xs : List Nat) : List Nat :=
  if (parseNumbers xs).isSome then xs else []

def parsedWords (bits : List Bool) : List Nat := checkedWords (decodedWords bits)

theorem validate_success (xs : List Nat) (h : (parseNumbers xs).isSome=true) :
    validate xs=xs++[1] := by
  unfold parseNumbers at h
  split at h
  · rename_i tag u q p e a b c data he
    dsimp only at h
    split_ifs at h with hv
    · simp only [ParsedInput.Valid] at hv
      simp [validate,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1,
        hv.2.2.2.2.2.1,hv.2.2.2.2.2.2.1,hv.2.2.2.2.2.2.2.1]
      exact hv.2.2.2.2.2.2.2.2
    · contradiction
  · contradiction

theorem validate_failure (xs : List Nat) (h : (parseNumbers xs).isSome=false) :
    ∃ pre,validate xs=pre++[0] := by
  by_cases hs : xs.length<8
  · exact ⟨[],short_validate xs hs⟩
  obtain ⟨tag,u,q,p,e,a,b,c,data,rfl⟩:=header_exists xs (by omega)
  dsimp only [validate]
  split_ifs with hh hd
  · have hv : (⟨tag,u,q,p,e,a,b,c,data⟩ : ParsedInput).Valid:=⟨hh.1,hh.2.1,
      hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2,hd⟩
    simp [parseNumbers,hv] at h
  · exact ⟨[tag,u,q,p,e,a,b,c]++data,rfl⟩
  · exact ⟨[tag,u,q,p,e,a,b,c],rfl⟩

theorem filtered_validate (xs : List Nat) :
    guardedRun Problem18RootParserFlagFilter20261001.delay
      Problem18RootParserFlagFilter20261001.accept
      (Lax51.BinaryWordEncoding.encode (validate xs))=
        Lax51.BinaryWordEncoding.encode (checkedWords xs) := by
  cases h : (parseNumbers xs).isSome with
  | true=>rw [validate_success xs h]; simpa [checkedWords,h] using
      Problem18RootParserFlagFilter20261001.accepted xs
  | false=>obtain ⟨pre,hp⟩:=validate_failure xs h
           rw [hp,Problem18RootParserFlagFilter20261001.rejected]
           simp [checkedWords,h,Lax51.BinaryWordEncoding.encode]

theorem decoded_parse (bits : List Bool) : parseNumbers (decodedWords bits)=parseBits bits := by
  cases h : (BitstringEncoding.bitDecode bits : Option (List Nat)) <;>
    simp [decodedWords,parseBits,h,parseNumbers]

theorem parsedWords_rejected (bits : List Bool) (h : parseBits bits=none) : parsedWords bits=[] := by
  simp [parsedWords,checkedWords,decoded_parse,h]

def serialize (d : ParsedInput) : List Nat :=
  [d.tag,d.unitary,d.q,d.p,d.e,d.a,d.b,d.c]++d.data

theorem accepted_allocation (bits : List Bool) (d : ParsedInput)
    (h : parseBits bits=some d) : d.e≤bits.length ∧ d.a*d.b*d.c*d.e≤bits.length :=
  Problem18RootParserBounds20261001.parsed_allocation_bound bits d h

open Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
variable {K : Type} [Field K] [Fintype K]

theorem parsed_source (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K) :
    parsedWords (sourceBits F u q A)=0::(header F u q a b c++tensorCoordinates F A) := by
  unfold parsedWords checkedWords
  rw [decoded_parse, parse_sourceBits F u q ha hb hc A]
  simp only [Option.isSome_some, ite_true, sourceBits, decoder_roundtrip]

end Mathproof.Problem18RootParserSemantics20261001
end

-- Module 277/1686: Mathproof.Meta.Problem18EncodedSourceCheck20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18EncodedSourceCheck20261001
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
  Problem18RootParser20261001 Problem18TypedSourceCheck20261001
open Problem18OrthogonalAssembly (RectTensor)

/-- Literal route codes: one is accepted immediately, two is boundary,
three is the large predicate. Zero is reserved for parser/source rejection. -/
def branch (B a b c : Nat) : Nat :=
  let s := shape (sortOrder a b c) a b c
  if s.2.1<B then 1 else if s.1=1 then 2 else 3

/-- The total parser and header-only dispatch; the original coefficients are
retained, together with the exact axis permutation needed by the branch. -/
def dispatch (B : Nat) (bits : List Bool) : Option (ParsedInput × Order × Nat) :=
  (parseBits bits).bind fun d=>
    if d.tag=0 then some (d,sortOrder d.a d.b d.c,branch B d.a d.b d.c) else none

theorem branch_small (B a b c : Nat) : branch B a b c=1 ↔ median a b c<B := by
  simp only [branch,sorted_middle_median]
  split_ifs <;> simp_all

theorem branch_range (B a b c : Nat) : 1≤branch B a b c ∧ branch B a b c≤3 := by
  unfold branch
  dsimp only
  split_ifs <;> omega

/-- All dimension-dependent allocations remain bounded by the actual input
length, before the selected matrix routine is called. -/
theorem dispatch_allocation (B : Nat) (bits : List Bool) (d : ParsedInput)
    (o : Order) (r : Nat) (h : dispatch B bits=some (d,o,r)) :
    d.Valid ∧ d.tag=0 ∧ o=sortOrder d.a d.b d.c ∧ r=branch B d.a d.b d.c ∧
      d.e≤bits.length ∧ d.a*d.b*d.c*d.e≤bits.length := by
  unfold dispatch at h
  cases hp : parseBits bits with
  | none=>simp [hp] at h
  | some d'=>
    simp only [hp,Option.bind_some] at h
    split_ifs at h with ht
    have he := Option.some.inj h
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1,h2,h3⟩ := he
    rw [←h1,←h2,←h3]
    have ha := Problem18RootParserSemantics20261001.accepted_allocation bits d' hp
    have hv : d'.Valid := by
      rw [←Problem18RootParserSemantics20261001.decoded_parse] at hp
      exact parseNumbers_valid _ _ hp
    exact ⟨hv,ht,rfl,rfl,ha⟩

end Mathproof.Problem18EncodedSourceCheck20261001
end

-- Module 278/1686: Mathproof.Meta.Problem18IMPSourceDispatch20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPSourceDispatch20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18TensorSorting20261001 Problem18EncodedSourceCheck20261001

/-- A comparison branch preserving the stable tie order of `sortOrder`. -/
def leCom (x y : String) (yes no : Com) : Com :=
  .ite (.lt (.var y) (.var x)) no yes

def sortCom (f : Order → Com) : Com :=
  leCom "a" "b"
    (leCom "b" "c" (f .abc) (leCom "a" "c" (f .acb) (f .cab)))
    (leCom "a" "c" (f .bac) (leCom "b" "c" (f .bca) (f .cba)))

def orderCode : Order → Nat
  | .abc=>0 | .acb=>1 | .bac=>2 | .bca=>3 | .cab=>4 | .cba=>5

def minimumName : Order → String
  | .abc | .acb=>"a" | .bac | .bca=>"b" | .cab | .cba=>"c"
def middleName : Order → String
  | .abc | .cba=>"b" | .acb | .bca=>"c" | .bac | .cab=>"a"

def branchCom (B : Nat) (o : Order) : Com :=
  .ite (.lt (.var (middleName o)) (.lit B)) (.write (.lit 1))
    (.ite (.eq (.var (minimumName o)) (.lit 1)) (.write (.lit 2)) (.write (.lit 3)))

def leafCom (B : Nat) (o : Order) : Com :=
  .seq (.write (.lit (orderCode o))) (branchCom B o)

/-- Literal header dispatcher, returning [order,branch], or [0] for query tags.
Every test is a bounded comparison and every output is at most five. -/
def routeCom (B : Nat) : Com :=
  .ite (.eq (.var "tag") (.lit 0)) (sortCom (leafCom B)) (.write (.lit 0))

def routeWords (B tag a b c : Nat) : List Nat :=
  if tag=0 then [orderCode (sortOrder a b c),branch B a b c] else [0]

theorem leCom_run (W : Nat) (σ τ : Env) (x y : String) (yes no : Com)
    (T : Nat) (hx : σ.vars x<W) (hy : σ.vars y<W)
    (h : Run W (if σ.vars x≤σ.vars y then yes else no) σ τ T) :
    Run W (leCom x y yes no) σ τ (T+4) := by
  have he := evalB_condLt (evalB_var hy) (evalB_var hx)
  by_cases hh : σ.vars x≤σ.vars y
  · have hc : (Cond.lt (.var y) (.var x)).evalB W σ=some false := by
      simpa only [show ¬σ.vars y<σ.vars x by omega,decide_false] using he
    have hr := Run.ite_false (c:=no) hc (by simpa only [if_pos hh] using h)
    simpa [leCom,Cond.size,Expr.size,Nat.add_comm] using hr
  · have hc : (Cond.lt (.var y) (.var x)).evalB W σ=some true := by
      simpa only [show σ.vars y<σ.vars x by omega,decide_true] using he
    have hr := Run.ite_true (d:=yes) hc (by simpa only [if_neg hh] using h)
    simpa [leCom,Cond.size,Expr.size,Nat.add_comm] using hr

theorem sortCom_run (W : Nat) (σ τ : Env) (f : Order → Com) (T : Nat)
    (ha : σ.vars "a"<W) (hb : σ.vars "b"<W) (hc : σ.vars "c"<W)
    (h : Run W (f (sortOrder (σ.vars "a") (σ.vars "b") (σ.vars "c"))) σ τ T) :
    Run W (sortCom f) σ τ (T+12) := by
  unfold sortCom
  apply leCom_run W σ τ "a" "b" _ _ (T+8) ha hb
  by_cases hab : σ.vars "a"≤σ.vars "b"
  · simp only [if_pos hab]
    apply leCom_run W σ τ "b" "c" _ _ (T+4) hb hc
    by_cases hbc : σ.vars "b"≤σ.vars "c"
    · have hh : Run W (f .abc) σ τ T := by simpa only [sortOrder,if_pos hab,if_pos hbc] using h
      simpa only [if_pos hbc] using hh.mono (Nat.le_add_right T 4)
    · simp only [if_neg hbc]
      apply leCom_run W σ τ "a" "c" _ _ T ha hc
      simpa only [sortOrder,if_pos hab,if_neg hbc,apply_ite f] using h
  · simp only [if_neg hab]
    apply leCom_run W σ τ "a" "c" _ _ (T+4) ha hc
    by_cases hac : σ.vars "a"≤σ.vars "c"
    · have hh : Run W (f .bac) σ τ T := by simpa only [sortOrder,if_neg hab,if_pos hac] using h
      simpa only [if_pos hac] using hh.mono (Nat.le_add_right T 4)
    · simp only [if_neg hac]
      apply leCom_run W σ τ "b" "c" _ _ T hb hc
      simpa only [sortOrder,if_neg hab,if_neg hac,apply_ite f] using h

def branchValue (B : Nat) (o : Order) (σ : Env) : Nat :=
  if σ.vars (middleName o)<B then 1 else if σ.vars (minimumName o)=1 then 2 else 3

theorem branchCom_run (B W : Nat) (σ : Env) (o : Order)
    (hW : 5<W) (hB : B<W) (hv : ∀x,σ.vars x<W) :
    Run W (branchCom B o) σ {σ with out:=σ.out++[branchValue B o σ]} 10 := by
  have ht := evalB_condLt (evalB_var (hv (middleName o))) (evalB_lit hB)
  have he := evalB_condEq (evalB_var (hv (minimumName o))) (evalB_lit (by omega : 1<W))
  have hw (n : Nat) (hn : n<W) : Run W (.write (.lit n)) σ {σ with out:=σ.out++[n]} 2 :=
    Run.write (evalB_lit hn)
  by_cases hs : σ.vars (middleName o)<B
  · have hc : (Cond.lt (.var (middleName o)) (.lit B)).evalB W σ=some true := by simpa [hs] using ht
    have hr := Run.ite_true (d:=.ite (.eq (.var (minimumName o)) (.lit 1)) (.write (.lit 2)) (.write (.lit 3))) hc (hw 1 (by omega))
    simpa only [branchCom,branchValue,if_pos hs] using hr.mono (by simp [Cond.size,Expr.size])
  · have hc : (Cond.lt (.var (middleName o)) (.lit B)).evalB W σ=some false := by simpa [hs] using ht
    by_cases heq : σ.vars (minimumName o)=1
    · have hc' : (Cond.eq (.var (minimumName o)) (.lit 1)).evalB W σ=some true := by simpa [heq] using he
      have hr := Run.ite_false (c:=.write (.lit 1)) hc (Run.ite_true (d:=.write (.lit 3)) hc' (hw 2 (by omega)))
      simpa only [branchCom,branchValue,if_neg hs,if_pos heq] using hr.mono (by simp [Cond.size,Expr.size])
    · have hc' : (Cond.eq (.var (minimumName o)) (.lit 1)).evalB W σ=some false := by simpa [heq] using he
      have hr := Run.ite_false (c:=.write (.lit 1)) hc (Run.ite_false (c:=.write (.lit 2)) hc' (hw 3 (by omega)))
      simpa only [branchCom,branchValue,if_neg hs,if_neg heq] using hr.mono (by simp [Cond.size,Expr.size])

theorem branchValue_sorted (B : Nat) (σ : Env) :
    branchValue B (sortOrder (σ.vars "a") (σ.vars "b") (σ.vars "c")) σ=
      branch B (σ.vars "a") (σ.vars "b") (σ.vars "c") := by
  generalize ho : sortOrder (σ.vars "a") (σ.vars "b") (σ.vars "c")=o
  cases o <;> simp [branchValue,branch,ho,shape,minimumName,middleName]

theorem leafCom_run (B W : Nat) (σ : Env) (o : Order)
    (hW : 5<W) (hB : B<W) (hv : ∀x,σ.vars x<W) :
    Run W (leafCom B o) σ
      {σ with out:=σ.out++[orderCode o,branchValue B o σ]} 12 := by
  have ho : orderCode o<W := by cases o <;> simp [orderCode] <;> omega
  have hw := Run.write (σ:=σ) (evalB_lit ho)
  have hb := branchCom_run B W {σ with out:=σ.out++[orderCode o]} o hW hB hv
  simpa [leafCom,branchValue,List.append_assoc] using hw.seq hb

/-- Actual bounded execution of the fixed header dispatch, with no field or
matrix routine supplied as a premise. All input and array cells are preserved. -/
theorem routeCom_run (B W : Nat) (σ : Env) (hW : 5<W) (hB : B<W)
    (hv : ∀x,σ.vars x<W) :
    Run W (routeCom B) σ
      {σ with out:=σ.out++routeWords B (σ.vars "tag") (σ.vars "a") (σ.vars "b") (σ.vars "c")} 40 := by
  have ht := evalB_condEq (evalB_var (hv "tag")) (evalB_lit (by omega : 0<W))
  by_cases htag : σ.vars "tag"=0
  · have hc : (Cond.eq (.var "tag") (.lit 0)).evalB W σ=some true := by simpa [htag] using ht
    have hl := leafCom_run B W σ (sortOrder (σ.vars "a") (σ.vars "b") (σ.vars "c")) hW hB hv
    have hs := sortCom_run W σ _ (leafCom B) 12 (hv "a") (hv "b") (hv "c") hl
    have hr := Run.ite_true (d:=.write (.lit 0)) hc hs
    simpa [routeCom,routeWords,htag,branchValue_sorted] using hr.mono (by simp [Cond.size,Expr.size])
  · have hc : (Cond.eq (.var "tag") (.lit 0)).evalB W σ=some false := by simpa [htag] using ht
    have hw := Run.write (σ:=σ) (evalB_lit (by omega : 0<W))
    have hr := Run.ite_false (c:=sortCom (leafCom B)) hc hw
    simpa [routeCom,routeWords,htag] using hr.mono (by simp [Cond.size,Expr.size])

/-! ### Refinement of the encoded dispatch -/

theorem orderCode_lt (o : Order) : orderCode o<6 := by cases o <;> simp [orderCode]

/-- On a source header the IMP router emits exactly the code of the stable sort
order and the literal branch code of `dispatch`. -/
theorem routeWords_source (B a b c : Nat) :
    routeWords B 0 a b c=[orderCode (sortOrder a b c),branch B a b c] := by
  simp [routeWords]

/-- Whenever the encoded dispatcher accepts, the router's words are the
order/branch pair it returns. -/
theorem routeWords_dispatch (B : Nat) (bits : List Bool) (d : Problem18RootParser20261001.ParsedInput)
    (o : Order) (r : Nat) (h : dispatch B bits=some (d,o,r)) :
    routeWords B d.tag d.a d.b d.c=[orderCode o,r] := by
  obtain ⟨-,ht,ho,hr,-⟩ := dispatch_allocation B bits d o r h
  simp [routeWords,ht,ho,hr]

end Mathproof.Problem18IMPSourceDispatch20261001
end

-- Module 336/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLiteralOperandPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! The literal branch of operand evaluation, with exactly the same boundary
contract as the memory branches: the accumulator and encoded memory are
preserved, all scratch stacks are empty, and the low word of the operand is
returned (least-significant end first) on `work0`.  The quotient retained in
the finite control records whether a program literal exceeded the word. -/

def literalOperandProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    Sum LiteralWordLabel R → TM2.Stmt
      (fun _ : CoreStack => SparseSymbol)
      (Sum LiteralWordLabel R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft literalWordCoreRenaming FullInterpreterState.literalLens
      (boundedLiteralWordProgram N) .done returnLabel)
    right

def literalOperandStartCfg {N : ℕ} {R : Type}
    (n : ℕ) (hn : n ≤ N) (w accumulator : ℕ)
    (m : SparseMemory) (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (Sum LiteralWordLabel R) (FullInterpreterState N) :=
  lensRenamedCfg literalWordCoreRenaming FullInterpreterState.literalLens
    (boundedLiteralWordCfg N .emit ⟨n, by omega⟩
      ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
    state (operandBoundaryBase w accumulator m base)

theorem literalOperand_return_bridge {N : ℕ} {R : Type}
    (n : ℕ) (hn : n ≤ N) (w accumulator : ℕ)
    (m : SparseMemory) (returnLabel : R)
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg literalWordCoreRenaming FullInterpreterState.literalLens
      returnLabel
      (boundedLiteralWordCfg N .done
        ⟨n / 2 ^ w, by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
        ((fixedBits w accumulator).map SparseSymbol.bit) []
        ((fixedBits w n).reverse.map SparseSymbol.bit))
      state (operandBoundaryBase w accumulator m base) =
    cleanReturnCfg returnLabel
        (FullInterpreterState.literalLens.put state
          ⟨none, ⟨n / 2 ^ w, by
            exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
        (operandResultBase w accumulator (n % 2 ^ w) m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    literalWordCoreRenaming, literalWordCoreDecode, boundedLiteralWordCfg,
    literalWordStacks, operandBoundaryBase, operandResultBase,
    renamedStacks, fixedBits_mod_word]
  funext k
  cases k <;> simp [renamedStacks, literalWordCoreRenaming,
    literalWordCoreDecode, boundedLiteralWordCfg, literalWordStacks,
    operandBoundaryBase, operandResultBase, fixedBits_mod_word,
    List.map_reverse]

theorem literalOperand_correct {N : ℕ} {R : Type}
    (n : ℕ) (hn : n ≤ N) (w accumulator : ℕ)
    (m : SparseMemory) (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (literalOperandProgram returnLabel right)))^[2 * w + 3])
      (some (literalOperandStartCfg (R := R) n hn w accumulator m state base)) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel
        (FullInterpreterState.literalLens.put state
          ⟨none, ⟨n / 2 ^ w, by
            exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
        (operandResultBase w accumulator (operandWordValue w (.lit n) m)
          m base))) := by
  have h := run_lensPhase_to_right literalWordCoreRenaming
    FullInterpreterState.literalLens (boundedLiteralWordProgram N)
    .done (by rfl) returnLabel right
    (boundedLiteralWord_correct_exact N n hn
      ((fixedBits w accumulator).map SparseSymbol.bit) []) rfl
    state (operandBoundaryBase w accumulator m base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at h
  rw [literalOperand_return_bridge n hn w accumulator m returnLabel state base]
    at h
  simpa [literalOperandProgram, literalOperandStartCfg, operandWordValue, sparseValue, Microcode.Op.value] using h

theorem transport_iterate_literal_right {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    {steps : Nat}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)}
    (hrun : ((fun o => o.bind (TM2.step right))^[steps])
      (some c) = some d) :
    ((fun o => o.bind (TM2.step
      (literalOperandProgram returnLabel right)))^[steps])
      (some (mapLabelCfg Sum.inr c)) =
    some (mapLabelCfg Sum.inr d) := by
  exact transport_iterate_liftRightProgram
    (lensPhaseLeft literalWordCoreRenaming FullInterpreterState.literalLens
      (boundedLiteralWordProgram N) .done returnLabel)
    right hrun

end Lax51Proofs.RamToTM
end

-- Module 337/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMAddPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

private theorem iterate_two_more_m0336 {X : Type} (f : X → X) (n : ℕ)
    {x y : X} (h : (f^[n]) (f (f x)) = y) :
    (f^[n + 2]) x = y := by
  rw [show n + 2 = (n + 1) + 1 by omega,
    Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact h

abbrev AddFinishLabel (R : Type) := Sum SymbolMoveLabel R
abbrev AddTailLabel (R : Type) := Sum AddLabel (AddFinishLabel R)
abbrev AddPipelineLabel (R : Type) := Sum SymbolMoveLabel (AddTailLabel R)

def addResultMoveProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    AddFinishLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (AddFinishLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def addTailProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    AddTailLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (AddTailLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft binaryCoreRenaming InterpreterMacroState.addLens
      sparseAddCoreProgram .done (Sum.inl .loop))
    (addResultMoveProgram returnLabel right)

def addPipelineProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    AddPipelineLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (AddPipelineLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done (Sum.inl .loop))
    (addTailProgram returnLabel right)

def addPipelineBase (left : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => left.map SparseSymbol.bit
  | .work0 | .work1 | .work2 | .work3
  | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

theorem moveOperand_add_bridge {R : Type} (left rightBits : List Bool)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens
      (Sum.inl AddLabel.loop : AddTailLabel R)
      (symbolMoveLocalCfg .done [] (rightBits.map SparseSymbol.bit))
      default (addPipelineBase left base) =
    lensRenamedCfg (Λx := AddFinishLabel R) binaryCoreRenaming
      InterpreterMacroState.addLens
      (sparseAddLocalCfg false left rightBits []) default
      (addPipelineBase left base) := by
  simp [phaseReturnCfg, lensRenamedCfg,
    addPipelineBase, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, binaryCoreRenaming, binaryCoreDecode,
    symbolMoveLocalCfg, sparseAddLocalCfg, symbolMoveStacks,
    mapAlphabetStacks, addStackFamily]
  constructor
  · rfl
  · funext k
    cases k <;> first | rfl | simp [renamedStacks, binaryCoreRenaming,
      binaryCoreDecode, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      mapAlphabetStacks, addStackFamily, symbolMoveStacks, List.map_reverse,
      sparseBitEncode, Function.update]

def addAfterState (left rightBits : List Bool) : InterpreterMacroState :=
  InterpreterMacroState.addLens.put default
    ⟨addCarryOut left rightBits false, none, none⟩

theorem add_resultMove_bridge {R : Type} (left rightBits : List Bool)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg binaryCoreRenaming InterpreterMacroState.addLens
      (Sum.inl SymbolMoveLabel.loop : AddFinishLabel R)
      (sparseAddLocalDoneCfg (addCarryOut left rightBits false) []
        (addBits left rightBits false).reverse)
      default (addPipelineBase left base) =
    lensRenamedCfg (Λx := R)
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop
        ((addBits left rightBits false).reverse.map SparseSymbol.bit) [])
      (addAfterState left rightBits) (addPipelineBase left base) := by
  simp [phaseReturnCfg, lensRenamedCfg,
    addAfterState, addPipelineBase, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, binaryCoreRenaming, binaryCoreDecode,
    symbolMoveLocalCfg, sparseAddLocalDoneCfg, symbolMoveStacks,
    mapAlphabetStacks, addStackFamily]
  constructor
  · rfl
  · funext k
    cases k <;> first | rfl | simp [renamedStacks, binaryCoreRenaming,
      binaryCoreDecode, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      mapAlphabetStacks, addStackFamily, symbolMoveStacks, List.map_reverse,
      sparseBitEncode, Function.update]

theorem addPipeline_correct {R : Type} (returnLabel : R)
    (rightProgram : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState)
    (left rightBits : List Bool) (hlen : left.length = rightBits.length)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step (addPipelineProgram returnLabel rightProgram)))^[
      3 * left.length + 6])
      (some (lensRenamedCfg
        (symbolMoveCoreRenaming .work0 .work1 (by decide))
        InterpreterMacroState.moveLens
        (symbolMoveLocalCfg .loop (rightBits.reverse.map SparseSymbol.bit) [])
        default (addPipelineBase left base))) =
    some (mapLabelCfg (fun l : AddTailLabel R => Sum.inr l)
      (mapLabelCfg (fun l : AddFinishLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
      (phaseReturnCfg
        (symbolMoveCoreRenaming .work0 .accumulator (by decide))
        InterpreterMacroState.moveLens returnLabel
        (symbolMoveLocalCfg .done []
          ((addBits left rightBits false).map SparseSymbol.bit))
        (addAfterState left rightBits) (addPipelineBase left base))))) := by
  let moveToOperand := symbolMoveCoreRenaming .work0 .work1 (by decide)
  let moveToAccumulator := symbolMoveCoreRenaming .work0 .accumulator (by decide)
  have h₁ := run_lensPhase_to_right moveToOperand
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl AddLabel.loop) (addTailProgram returnLabel rightProgram)
    (symbolMoveLocal_correct (rightBits.reverse.map SparseSymbol.bit) []) rfl
    default (addPipelineBase left base)
  simp only [List.length_map, List.length_reverse] at h₁
  simp only [List.append_nil] at h₁
  dsimp [moveToOperand] at h₁
  rw [show (rightBits.reverse.map SparseSymbol.bit).reverse =
      rightBits.map SparseSymbol.bit by simp] at h₁
  rw [moveOperand_add_bridge (R := R) left rightBits base] at h₁
  have h₁' := iterate_two_more_m0336
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (AddPipelineLabel R) InterpreterMacroState) =>
      o.bind (TM2.step (addPipelineProgram returnLabel rightProgram)))
    rightBits.length
    (x := some (lensRenamedCfg
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop (rightBits.reverse.map SparseSymbol.bit) [])
      default (addPipelineBase left base))) h₁
  have h₂ := run_lensPhase_to_right binaryCoreRenaming
    InterpreterMacroState.addLens sparseAddCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (addResultMoveProgram returnLabel rightProgram)
    (sparseAddLocal_correct false left rightBits [] hlen) rfl
    default (addPipelineBase left base)
  simp only [List.append_nil] at h₂
  rw [add_resultMove_bridge (R := R) left rightBits base] at h₂
  have h₃ := run_lensPhase_to_right moveToAccumulator
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    returnLabel rightProgram
    (symbolMoveLocal_correct
      ((addBits left rightBits false).reverse.map SparseSymbol.bit) []) rfl
    (addAfterState left rightBits) (addPipelineBase left base)
  simp only [List.length_map, List.length_reverse] at h₃
  simp only [List.append_nil] at h₃
  simp only [List.map_reverse, List.reverse_reverse] at h₃
  have h₃raw := h₃
  have h₃' :
      ((fun o => o.bind (TM2.step
        (addResultMoveProgram returnLabel rightProgram)))^[
          (addBits left rightBits false).length + 2])
        (some (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .accumulator (by decide))
          InterpreterMacroState.moveLens
          (symbolMoveLocalCfg .loop
            ((addBits left rightBits false).reverse.map SparseSymbol.bit) [])
          (addAfterState left rightBits) (addPipelineBase left base))) =
        some (mapLabelCfg (fun l : R => Sum.inr l)
          (phaseReturnCfg
            (symbolMoveCoreRenaming .work0 .accumulator (by decide))
            InterpreterMacroState.moveLens returnLabel
            (symbolMoveLocalCfg .done []
              ((addBits left rightBits false).map SparseSymbol.bit))
            (addAfterState left rightBits) (addPipelineBase left base))) := by
    simpa [addResultMoveProgram, moveToAccumulator,
      List.map_reverse] using h₃raw
  have h₂₃ := chain_liftRightProgram
    (lensPhaseLeft binaryCoreRenaming InterpreterMacroState.addLens
      sparseAddCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
    (addResultMoveProgram returnLabel rightProgram) h₂ h₃'
  have h := chain_liftRightProgram
    (lensPhaseLeft moveToOperand InterpreterMacroState.moveLens
      symbolMoveCoreProgram .done (Sum.inl AddLabel.loop))
    (addTailProgram returnLabel rightProgram) h₁' h₂₃
  have hadd : (addBits left rightBits false).length = left.length :=
    addBits_length_of_eq false hlen
  rw [hadd] at h
  have htime : 3 * left.length + 6 =
      rightBits.length + 2 + (left.length + 1 + 1 + (left.length + 2)) := by
    omega
  rw [htime]
  simpa [addPipelineProgram, moveToOperand] using h

end Lax51Proofs.RamToTM
end

-- Module 338/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullAddMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev FullAddLabel := AddPipelineLabel Unit

def closedAddPipelineProgram : FullAddLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) FullAddLabel
      InterpreterMacroState :=
  addPipelineProgram () (fun _ => .halt)

def closedAddDone : FullAddLabel :=
  Sum.inr (Sum.inr (Sum.inr ()))

@[simp] theorem closedAddPipelineProgram_done :
    closedAddPipelineProgram closedAddDone = .halt := rfl

abbrev FullAddPhaseLabel (R : Type) := Sum FullAddLabel R

def fullAddPhaseProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullAddPhaseLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullAddPhaseLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft coreIdentityRenaming FullInterpreterState.macroLens
      closedAddPipelineProgram closedAddDone returnLabel)
    right

def addInitialLocal (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      FullAddLabel InterpreterMacroState :=
  lensRenamedCfg (Λx := AddTailLabel Unit)
    (symbolMoveCoreRenaming .work0 .work1 (by decide))
    InterpreterMacroState.moveLens
    (symbolMoveLocalCfg .loop
      ((fixedBits w b).reverse.map SparseSymbol.bit) [])
    default (addPipelineBase (fixedBits w a)
      (operandBoundaryBase w a m base))

def addFinalLocal (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      FullAddLabel InterpreterMacroState :=
  mapLabelCfg (fun l : AddTailLabel Unit => Sum.inr l)
    (mapLabelCfg (fun l : AddFinishLabel Unit => Sum.inr l)
      (mapLabelCfg (fun l : Unit => Sum.inr l)
        (phaseReturnCfg
          (symbolMoveCoreRenaming .work0 .accumulator (by decide))
          InterpreterMacroState.moveLens ()
          (symbolMoveLocalCfg .done []
            ((addBits (fixedBits w a) (fixedBits w b) false).map
              SparseSymbol.bit))
          (addAfterState (fixedBits w a) (fixedBits w b))
          (addPipelineBase (fixedBits w a)
            (operandBoundaryBase w a m base)))))

theorem addPhase_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N)
    (ambientStacks : CoreStack -> List SparseSymbol) :
    phaseReturnCfg coreIdentityRenaming FullInterpreterState.macroLens
      returnLabel (addFinalLocal w a b m base) ambient ambientStacks =
    cleanReturnCfg returnLabel
      (FullInterpreterState.macroLens.put ambient
        (addFinalLocal w a b m base).var)
      (operandBoundaryBase w ((a + b) % 2 ^ w) m base) := by
  dsimp [addFinalLocal]
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    coreIdentityRenaming, renamedStacks_coreIdentity, addPipelineBase,
    operandBoundaryBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, renamedStacks, fixedBits_add,
    fixedBits_mod_word]
  funext k
  cases k <;> simp [addPipelineBase, operandBoundaryBase,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, renamedStacks, fixedBits_add, fixedBits_mod_word]

theorem fullAddPhase_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step
        (fullAddPhaseProgram returnLabel right)))^[3 * w + 7])
        (some (lensRenamedCfg coreIdentityRenaming
          FullInterpreterState.macroLens (addInitialLocal w a b m base)
          ambient (operandResultBase w a b m base))) =
      some (mapLabelCfg Sum.inr
        (cleanReturnCfg returnLabel finalState
          (operandBoundaryBase w ((a + b) % 2 ^ w) m base))) := by
  have hsmall := addPipeline_correct () (fun _ => .halt)
    (fixedBits w a) (fixedBits w b) (by simp)
    (operandBoundaryBase w a m base)
  change _ = some (addFinalLocal w a b m base) at hsmall
  have h := run_lensPhase_to_right coreIdentityRenaming
    FullInterpreterState.macroLens closedAddPipelineProgram closedAddDone
    closedAddPipelineProgram_done returnLabel right hsmall rfl ambient
    (operandResultBase w a b m base)
  rw [addPhase_return_bridge returnLabel w a b m base ambient
    (operandResultBase w a b m base)] at h
  let finalState := FullInterpreterState.macroLens.put ambient
    (addFinalLocal w a b m base).var
  refine ⟨finalState, ?_⟩
  simpa [fullAddPhaseProgram, addInitialLocal, finalState] using h

end Lax51Proofs.RamToTM
end

-- Module 339/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMIndirectOperandPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev IndirectTransferLabel (R : Type) :=
  QueryTransferLabel (DirectOperandTail R)
abbrev IndirectOperandLabel (R : Type) :=
  DirectOperandLabel (IndirectTransferLabel R)

def indirectTransferProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    IndirectTransferLabel R → TM2.Stmt
      (fun _ : CoreStack => SparseSymbol)
      (IndirectTransferLabel R) (FullInterpreterState N) :=
  queryTransferProgram (Sum.inl LookupInitLabel.init)
    (directOperandTailProgram returnLabel right)

def indirectOperandProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    IndirectOperandLabel R → TM2.Stmt
      (fun _ : CoreStack => SparseSymbol)
      (IndirectOperandLabel R) (FullInterpreterState N) :=
  directOperandProgram (Sum.inl SymbolMoveLabel.loop)
    (indirectTransferProgram returnLabel right)

theorem cleanReturn_queryTransfer_bridge {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    cleanReturnCfg (Sum.inl SymbolMoveLabel.loop : QueryTransferLabel R)
      state (operandResultBase w accumulator query m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfgState .loop
        (FullInterpreterState.moveLens.get state)
        ((fixedBits w query).reverse.map SparseSymbol.bit) [])
      state (operandResultBase w accumulator query m base) := by
  simp [cleanReturnCfg, lensRenamedCfg, symbolMoveLocalCfgState,
    symbolMoveStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    operandResultBase, renamedStacks]
  constructor
  · rw [FullInterpreterState.moveLens.put_get]
  · funext k
    cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveLocalCfgState, symbolMoveStacks,
      operandResultBase, List.map_reverse]

theorem queryTransfer_init_bridge {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work2 .work1 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl LookupInitLabel.init : DirectOperandTail R)
      (symbolMoveLocalCfg .done []
        ((fixedBits w query).reverse.map SparseSymbol.bit))
      state (lookupQueryBase w accumulator query m base) =
    lookupInitCfg (R := R)
      (FullInterpreterState.moveLens.put state default)
      (lookupQueryBase w accumulator query m base) := by
  simp [phaseReturnCfg, lookupInitCfg, lensRenamedCfg,
    symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, lookupQueryBase,
    renamedStacks, List.map_reverse]
  funext k
  cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
    lookupQueryBase, List.map_reverse]

theorem transport_iterate_indirectTransfer_right {N : ℕ} {R : Type}
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    {steps : ℕ}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (DirectOperandTail R) (FullInterpreterState N)}
    (hrun : ((fun o => o.bind (TM2.step
      (directOperandTailProgram returnLabel right)))^[steps])
      (some c) = some d) :
    ((fun o => o.bind (TM2.step
      (indirectTransferProgram returnLabel right)))^[steps])
      (some (mapLabelCfg Sum.inr (mapLabelCfg Sum.inr c))) =
    some (mapLabelCfg Sum.inr (mapLabelCfg Sum.inr d)) := by
  have h₁ := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work2 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl LookupInitLabel.init))
    (directOperandTailProgram returnLabel right) hrun
  have h₂ := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (queryTransferTailProgram (Sum.inl LookupInitLabel.init)
      (directOperandTailProgram returnLabel right)) h₁
  simpa [indirectTransferProgram, queryTransferProgram] using h₂

def embedDirectTailReturnCfg {N : ℕ} {R : Type}
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (DirectOperandTail R) (FullInterpreterState N) :=
  mapLabelCfg Sum.inr <| mapLabelCfg Sum.inr <|
    mapLabelCfg Sum.inr <| mapLabelCfg Sum.inr <|
      mapLabelCfg Sum.inr c

def embedIndirectTransferReturnCfg {N : ℕ} {R : Type}
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (IndirectTransferLabel R) (FullInterpreterState N) :=
  mapLabelCfg Sum.inr <| mapLabelCfg Sum.inr <|
    embedDirectTailReturnCfg c

def embedIndirectReturnCfg {N : ℕ} {R : Type}
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (IndirectOperandLabel R) (FullInterpreterState N) :=
  embedDirectReturnCfg (embedIndirectTransferReturnCfg c)

theorem transport_iterate_directTail_right {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    {steps : Nat}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)}
    (hrun : ((fun o => o.bind (TM2.step right))^[steps])
      (some c) = some d) :
    ((fun o => o.bind (TM2.step
      (directOperandTailProgram returnLabel right)))^[steps])
      (some (embedDirectTailReturnCfg c)) =
    some (embedDirectTailReturnCfg d) := by
  have h1 := transport_iterate_liftRightProgram
    (lensPhaseLeft zeroWordCoreRenaming FullInterpreterState.zeroLens
      zeroWordProgram .done returnLabel) right hrun
  have h2 := transport_iterate_liftRightProgram
    (lookupDecisionProgram returnLabel)
    (unifiedCleanFinishProgram returnLabel right) h1
  have h3 := transport_iterate_liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl LookupDecisionLabel.decide))
    (unifiedCleanAfterProgram returnLabel right) h2
  have h4 := transport_iterate_liftRightProgram
    (lensMultiPhaseLeft lookupCoreRenaming FullInterpreterState.lookupLens
      lookupScanProgram lookupExit lookupRecordOutcome)
    (unifiedCleanTailProgram returnLabel right) h3
  have h5 := transport_iterate_liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right) h4
  simpa [directOperandTailProgram, unifiedCleanLookupProgram,
    unifiedLookupProgram, unifiedCleanTailProgram, unifiedCleanAfterProgram,
    unifiedCleanFinishProgram, embedDirectTailReturnCfg] using h5

theorem transport_iterate_indirect_right {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    {steps : Nat}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)}
    (hrun : ((fun o => o.bind (TM2.step right))^[steps])
      (some c) = some d) :
    ((fun o => o.bind (TM2.step
      (indirectOperandProgram returnLabel right)))^[steps])
      (some (embedIndirectReturnCfg c)) =
    some (embedIndirectReturnCfg d) := by
  have htail := transport_iterate_directTail_right returnLabel right hrun
  have htransfer := transport_iterate_indirectTransfer_right
    returnLabel right htail
  have hall := transport_iterate_direct_right
    (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
    (indirectTransferProgram returnLabel right) htransfer
  simpa [embedIndirectReturnCfg, embedIndirectTransferReturnCfg, indirectOperandProgram] using hall

private theorem chain_iterations_m0338 {X : Type} (step : X → X)
    {a b c : X} {m n : ℕ}
    (h₁ : (step^[m]) a = b) (h₂ : (step^[n]) b = c) :
    (step^[m + n]) a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem indirectContinue_found {N : ℕ} {R : Type}
    (w accumulator pointer value : ℕ) (hp : pointer < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? pointer = some value)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ m.length * (12 * w + 22) + 14 * w + 31,
      ((fun o => o.bind (TM2.step
        (indirectTransferProgram returnLabel right)))^[steps])
        (some (cleanReturnCfg
          (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
          state (operandResultBase w accumulator pointer m base))) =
      some (embedIndirectTransferReturnCfg
        (cleanReturnCfg returnLabel
          (FullInterpreterState.moveLens.put
            (lookupRecordOutcome .found
              (FullInterpreterState.lookupLens.put
                (FullInterpreterState.moveLens.put state default)
                lookupInitialControl)) default)
          (operandResultBase w accumulator value m base))) := by
  have htransfer := queryTransfer_correct (R := DirectOperandTail R)
    w accumulator pointer m (Sum.inl LookupInitLabel.init)
    (directOperandTailProgram returnLabel right) state base
  have hb := queryTransfer_init_bridge (R := R) w accumulator pointer m base
    state
  have hb' := congrArg (fun c => some
    (mapLabelCfg (fun l : QueryTransferTail (DirectOperandTail R) =>
        (Sum.inr l : IndirectTransferLabel R))
      (mapLabelCfg (fun l : DirectOperandTail R => Sum.inr l) c))) hb
  have htransfer' := htransfer.trans hb'
  have htransfer'' :
      ((fun o => o.bind (TM2.step
        (indirectTransferProgram returnLabel right)))^[2 * w + 4])
        (some (cleanReturnCfg
          (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
          state (operandResultBase w accumulator pointer m base))) =
      some (mapLabelCfg Sum.inr (mapLabelCfg Sum.inr
        (lookupInitCfg (R := R)
          (FullInterpreterState.moveLens.put state default)
          (lookupQueryBase w accumulator pointer m base)))) := by
    rw [cleanReturn_queryTransfer_bridge (R := DirectOperandTail R)
      w accumulator pointer m base state]
    exact htransfer'
  rcases directOperandTail_found w accumulator pointer value hp m hm hfind
      returnLabel right (FullInterpreterState.moveLens.put state default) base with
    ⟨lookupSteps, hbound, hlookup⟩
  have hlift := transport_iterate_indirectTransfer_right returnLabel right hlookup
  have hchain := chain_iterations_m0338
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (IndirectTransferLabel R) (FullInterpreterState N)) =>
      o.bind (TM2.step (indirectTransferProgram returnLabel right)))
    htransfer'' hlift
  refine ⟨2 * w + 4 + lookupSteps, by omega, ?_⟩
  simpa [embedIndirectTransferReturnCfg, embedDirectTailReturnCfg,
    lookupInitialControl] using hchain

theorem indirectContinue_missing {N : ℕ} {R : Type}
    (w accumulator pointer : ℕ) (hp : pointer < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? pointer = none)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (indirectTransferProgram returnLabel right)))^[
        m.length * (12 * w + 22) + 5 * w + 14])
      (some (cleanReturnCfg
        (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
        state (operandResultBase w accumulator pointer m base))) =
    some (embedIndirectTransferReturnCfg
      (cleanReturnCfg returnLabel
        (FullInterpreterState.zeroLens.put
          (FullInterpreterState.moveLens.put
            (lookupRecordOutcome .missing
              (FullInterpreterState.lookupLens.put
                (FullInterpreterState.moveLens.put state default)
                ⟨none, decide m.isEmpty, none, none⟩)) default) default)
        (operandResultBase w accumulator 0 m base))) := by
  have htransfer := queryTransfer_correct (R := DirectOperandTail R)
    w accumulator pointer m (Sum.inl LookupInitLabel.init)
    (directOperandTailProgram returnLabel right) state base
  have hb := queryTransfer_init_bridge (R := R) w accumulator pointer m base
    state
  have hb' := congrArg (fun c => some
    (mapLabelCfg (fun l : QueryTransferTail (DirectOperandTail R) =>
        (Sum.inr l : IndirectTransferLabel R))
      (mapLabelCfg (fun l : DirectOperandTail R => Sum.inr l) c))) hb
  have htransfer' := htransfer.trans hb'
  have htransfer'' :
      ((fun o => o.bind (TM2.step
        (indirectTransferProgram returnLabel right)))^[2 * w + 4])
        (some (cleanReturnCfg
          (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
          state (operandResultBase w accumulator pointer m base))) =
      some (mapLabelCfg Sum.inr (mapLabelCfg Sum.inr
        (lookupInitCfg (R := R)
          (FullInterpreterState.moveLens.put state default)
          (lookupQueryBase w accumulator pointer m base)))) := by
    rw [cleanReturn_queryTransfer_bridge (R := DirectOperandTail R)
      w accumulator pointer m base state]
    exact htransfer'
  have hlookup := directOperandTail_missing w accumulator pointer hp m hm hmissing
    returnLabel right (FullInterpreterState.moveLens.put state default) base
  have hlift := transport_iterate_indirectTransfer_right returnLabel right hlookup
  have hchain := chain_iterations_m0338
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (IndirectTransferLabel R) (FullInterpreterState N)) =>
      o.bind (TM2.step (indirectTransferProgram returnLabel right)))
    htransfer'' hlift
  have htime : 2 * w + 4 +
      (m.length * (12 * w + 22) + 3 * w + 10) =
      m.length * (12 * w + 22) + 5 * w + 14 := by omega
  rw [htime] at hchain
  simpa [embedIndirectTransferReturnCfg, embedDirectTailReturnCfg] using hchain

theorem indirectOperand_correct {N : ℕ} {R : Type}
    (address : ℕ) (haN : address ≤ N)
    (w accumulator : ℕ) (m : SparseMemory) (hm : m.Normalized w)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ 2 * (m.length * (12 * w + 22)) + 28 * w + 61,
      ∃ finalState : FullInterpreterState N,
      ((fun o => o.bind (TM2.step
        (indirectOperandProgram returnLabel right)))^[steps])
        (some (lensRenamedCfg literalQueryCoreRenaming
          FullInterpreterState.literalLens
          (boundedLiteralWordCfg N .emit ⟨address, by omega⟩
            ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          state (operandBoundaryBase w accumulator m base))) =
      some (embedIndirectReturnCfg
        (cleanReturnCfg returnLabel finalState
          (operandResultBase w accumulator
            (m.read (m.read (address % 2 ^ w))) m base))) := by
  let query := address % 2 ^ w
  have hquery : query < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  cases hfirst : m.find? query with
  | none =>
      have hreadFirst : m.read query = 0 := by
        have h := SparseMemory.find?_getD m query
        rw [hfirst] at h
        exact h.symm
      let state₁ := FullInterpreterState.zeroLens.put
        (FullInterpreterState.moveLens.put
          (lookupRecordOutcome LookupScanLabel.missing
            (FullInterpreterState.lookupLens.put
              (FullInterpreterState.literalLens.put state
                ⟨none, ⟨address / 2 ^ w, by
                  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
              ⟨none, decide m.isEmpty, none, none⟩)) default) default
      have hrunFirst := directOperand_missing_clean
        (R := IndirectTransferLabel R) address haN w accumulator m hm hfirst
        (Sum.inl SymbolMoveLabel.loop)
        (indirectTransferProgram returnLabel right) state base
      cases hsecond : m.find? 0 with
      | none =>
          have hreadSecond : m.read 0 = 0 := by
            have h := SparseMemory.find?_getD m 0
            rw [hsecond] at h
            exact h.symm
          have hcont := indirectContinue_missing w accumulator 0
            (Nat.two_pow_pos w) m hm hsecond returnLabel right state₁ base
          have hlift := transport_iterate_direct_right
            (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
            (indirectTransferProgram returnLabel right) hcont
          have hchain := chain_iterations_m0338
            (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
                (IndirectOperandLabel R) (FullInterpreterState N)) =>
              o.bind (TM2.step (indirectOperandProgram returnLabel right)))
            hrunFirst hlift
          let finalState := FullInterpreterState.zeroLens.put
            (FullInterpreterState.moveLens.put
              (lookupRecordOutcome LookupScanLabel.missing
                (FullInterpreterState.lookupLens.put
                  (FullInterpreterState.moveLens.put state₁ default)
                  ⟨none, decide m.isEmpty, none, none⟩)) default) default
          refine ⟨m.length * (12 * w + 22) + 5 * w + 13 +
              (m.length * (12 * w + 22) + 5 * w + 14), by omega,
            finalState, ?_⟩
          simpa [indirectOperandProgram, embedIndirectReturnCfg,
            hreadFirst, hreadSecond, query, state₁, finalState] using hchain
      | some value =>
          have hreadSecond : m.read 0 = value := by
            have h := SparseMemory.find?_getD m 0
            rw [hsecond] at h
            exact h.symm
          have hcont := indirectContinue_found w accumulator 0 value
            (Nat.two_pow_pos w) m hm hsecond returnLabel right state₁ base
          rcases hcont with ⟨contSteps, hcontBound, hcontRun⟩
          have hlift := transport_iterate_direct_right
            (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
            (indirectTransferProgram returnLabel right) hcontRun
          have hchain := chain_iterations_m0338
            (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
                (IndirectOperandLabel R) (FullInterpreterState N)) =>
              o.bind (TM2.step (indirectOperandProgram returnLabel right)))
            hrunFirst hlift
          let finalState := FullInterpreterState.moveLens.put
            (lookupRecordOutcome LookupScanLabel.found
              (FullInterpreterState.lookupLens.put
                (FullInterpreterState.moveLens.put state₁ default)
                lookupInitialControl)) default
          refine ⟨m.length * (12 * w + 22) + 5 * w + 13 + contSteps,
            by omega, finalState, ?_⟩
          simpa [indirectOperandProgram, embedIndirectReturnCfg,
            hreadFirst, hreadSecond, query, state₁, finalState,
            lookupInitialControl] using hchain
  | some pointer =>
      have hreadFirst : m.read query = pointer := by
        have h := SparseMemory.find?_getD m query
        rw [hfirst] at h
        exact h.symm
      have hp : pointer < 2 ^ w := by
        rw [← hreadFirst]
        exact SparseMemory.read_lt_of_normalized hm query
      let state₁ := FullInterpreterState.moveLens.put
        (lookupRecordOutcome LookupScanLabel.found
          (FullInterpreterState.lookupLens.put
            (FullInterpreterState.literalLens.put state
              ⟨none, ⟨address / 2 ^ w, by
                exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
            lookupInitialControl)) default
      rcases directOperand_found_clean
          (R := IndirectTransferLabel R) address haN w accumulator pointer m hm
          hfirst (Sum.inl SymbolMoveLabel.loop)
          (indirectTransferProgram returnLabel right) state base with
        ⟨firstSteps, hfirstBound, hrunFirst⟩
      cases hsecond : m.find? pointer with
      | none =>
          have hreadSecond : m.read pointer = 0 := by
            have h := SparseMemory.find?_getD m pointer
            rw [hsecond] at h
            exact h.symm
          have hcont := indirectContinue_missing w accumulator pointer hp
            m hm hsecond returnLabel right state₁ base
          have hlift := transport_iterate_direct_right
            (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
            (indirectTransferProgram returnLabel right) hcont
          have hchain := chain_iterations_m0338
            (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
                (IndirectOperandLabel R) (FullInterpreterState N)) =>
              o.bind (TM2.step (indirectOperandProgram returnLabel right)))
            hrunFirst hlift
          let finalState := FullInterpreterState.zeroLens.put
            (FullInterpreterState.moveLens.put
              (lookupRecordOutcome LookupScanLabel.missing
                (FullInterpreterState.lookupLens.put
                  (FullInterpreterState.moveLens.put state₁ default)
                  ⟨none, decide m.isEmpty, none, none⟩)) default) default
          refine ⟨firstSteps +
              (m.length * (12 * w + 22) + 5 * w + 14), by omega,
            finalState, ?_⟩
          simpa [indirectOperandProgram, embedIndirectReturnCfg,
            hreadFirst, hreadSecond, query, state₁, finalState,
            lookupInitialControl] using hchain
      | some value =>
          have hreadSecond : m.read pointer = value := by
            have h := SparseMemory.find?_getD m pointer
            rw [hsecond] at h
            exact h.symm
          rcases indirectContinue_found w accumulator pointer value hp
              m hm hsecond returnLabel right state₁ base with
            ⟨contSteps, hcontBound, hcontRun⟩
          have hlift := transport_iterate_direct_right
            (Sum.inl SymbolMoveLabel.loop : IndirectTransferLabel R)
            (indirectTransferProgram returnLabel right) hcontRun
          have hchain := chain_iterations_m0338
            (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
                (IndirectOperandLabel R) (FullInterpreterState N)) =>
              o.bind (TM2.step (indirectOperandProgram returnLabel right)))
            hrunFirst hlift
          let finalState := FullInterpreterState.moveLens.put
            (lookupRecordOutcome LookupScanLabel.found
              (FullInterpreterState.lookupLens.put
                (FullInterpreterState.moveLens.put state₁ default)
                lookupInitialControl)) default
          refine ⟨firstSteps + contSteps, by omega, finalState, ?_⟩
          simpa [indirectOperandProgram, embedIndirectReturnCfg,
            hreadFirst, hreadSecond, query, state₁, finalState,
            lookupInitialControl] using hchain

end Lax51Proofs.RamToTM
end

-- Module 340/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMOperandEvaluator20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

def operandArgument : Op -> Nat
  | .lit n | .mem n | .ind n => n

def OperandEvalLabel (o : Op) (R : Type) : Type :=
  match o with
  | .lit _ => Sum LiteralWordLabel R
  | .mem _ => DirectOperandLabel R
  | .ind _ => IndirectOperandLabel R

instance (o : Op) (R : Type) [Fintype R] : Fintype (OperandEvalLabel o R) := by
  cases o <;> dsimp [OperandEvalLabel] <;> infer_instance

def operandEvalProgram {N : Nat} {R : Type} (o : Op) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    OperandEvalLabel o R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (OperandEvalLabel o R) (FullInterpreterState N) :=
  match o with
  | .lit _ => literalOperandProgram returnLabel right
  | .mem _ => directOperandProgram returnLabel right
  | .ind _ => indirectOperandProgram returnLabel right

def operandEvalStartCfg {N : Nat} {R : Type} (o : Op)
    (hN : operandArgument o <= N) (w accumulator : Nat)
    (m : SparseMemory) (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (OperandEvalLabel o R) (FullInterpreterState N) :=
  match o with
  | .lit n => literalOperandStartCfg n (by simpa [operandArgument] using hN)
      w accumulator m state base
  | .mem a => lensRenamedCfg literalQueryCoreRenaming
      FullInterpreterState.literalLens
      (boundedLiteralWordCfg N .emit
        ⟨a, by simpa [operandArgument] using hN⟩
        ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
      state (operandBoundaryBase w accumulator m base)
  | .ind a => lensRenamedCfg literalQueryCoreRenaming
      FullInterpreterState.literalLens
      (boundedLiteralWordCfg N .emit
        ⟨a, by simpa [operandArgument] using hN⟩
        ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
      state (operandBoundaryBase w accumulator m base)

def embedOperandReturnCfg {N : Nat} {R : Type} (o : Op)
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (OperandEvalLabel o R) (FullInterpreterState N) :=
  match o with
  | .lit _ => mapLabelCfg Sum.inr c
  | .mem _ => embedDirectReturnCfg c
  | .ind _ => embedIndirectReturnCfg c

def operandEvalBound (w : Nat) (m : SparseMemory) : Nat :=
  2 * (m.length * (12 * w + 22)) + 28 * w + 61

theorem directOperand_correct_uniform {N : Nat} {R : Type}
    (address : Nat) (haN : address <= N)
    (w accumulator : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    ∃ steps, steps <= operandEvalBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (directOperandProgram returnLabel right)))^[steps])
        (some (operandEvalStartCfg (R := R) (.mem address) haN
          w accumulator m state base)) =
      some (embedDirectReturnCfg
        (cleanReturnCfg returnLabel finalState
          (operandResultBase w accumulator
            (operandWordValue w (.mem address) m) m base))) := by
  cases hfind : m.find? (address % 2 ^ w) with
  | none =>
      have hread : m.read (address % 2 ^ w) = 0 := by
        have h := SparseMemory.find?_getD m (address % 2 ^ w)
        rw [hfind] at h
        exact h.symm
      let finalState := FullInterpreterState.zeroLens.put
        (FullInterpreterState.moveLens.put
          (lookupRecordOutcome .missing
            (FullInterpreterState.lookupLens.put
              (FullInterpreterState.literalLens.put state
                ⟨none, ⟨address / 2 ^ w, by
                  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
              ⟨none, decide m.isEmpty, none, none⟩)) default) default
      refine ⟨m.length * (12 * w + 22) + 5 * w + 13, by
        simp [operandEvalBound]
        omega, finalState, ?_⟩
      simpa [OperandEvalLabel, operandEvalStartCfg, operandArgument, operandWordValue,
        sparseValue, Op.value, hread, finalState] using
        directOperand_missing_clean address haN w accumulator m hm hfind
          returnLabel right state base
  | some value =>
      have hread : m.read (address % 2 ^ w) = value := by
        have h := SparseMemory.find?_getD m (address % 2 ^ w)
        rw [hfind] at h
        exact h.symm
      have hvalue : value < 2 ^ w := by
        rw [← hread]
        exact SparseMemory.read_lt_of_normalized hm _
      rcases directOperand_found_clean address haN w accumulator value m hm
        hfind returnLabel right state base with ⟨steps, hsteps, hrun⟩
      let finalState := FullInterpreterState.moveLens.put
        (lookupRecordOutcome .found
          (FullInterpreterState.lookupLens.put
            (FullInterpreterState.literalLens.put state
              ⟨none, ⟨address / 2 ^ w, by
                exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
            ⟨none, true, none, none⟩)) default
      refine ⟨steps, ?_, finalState, ?_⟩
      · simp [operandEvalBound]
        omega
      · simpa [OperandEvalLabel, operandEvalStartCfg, operandArgument, operandWordValue,
          sparseValue, Op.value, hread,
          Nat.mod_eq_of_lt hvalue, finalState]
          using hrun

theorem operandEval_correct {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (w accumulator : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    ∃ steps, steps <= operandEvalBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (operandEvalProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg (R := R) o hN
          w accumulator m state base)) =
      some (embedOperandReturnCfg o
        (cleanReturnCfg returnLabel finalState
          (operandResultBase w accumulator (operandWordValue w o m) m base))) := by
  cases o with
  | lit n =>
      change n <= N at hN
      let finalState := FullInterpreterState.literalLens.put state
        ⟨none, ⟨n / 2 ^ w, by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩
      refine ⟨2 * w + 3, by simp [operandEvalBound]; omega,
        finalState, ?_⟩
      simpa [OperandEvalLabel, operandEvalProgram, operandEvalStartCfg, operandArgument,
        embedOperandReturnCfg, finalState] using
        literalOperand_correct n hN
          w accumulator m returnLabel right state base
  | mem a =>
      change a <= N at hN
      simpa [OperandEvalLabel, operandEvalProgram, embedOperandReturnCfg] using
        directOperand_correct_uniform a hN w accumulator m hm
          returnLabel right state base
  | ind a =>
      change a <= N at hN
      have hp : m.read (a % 2 ^ w) < 2 ^ w :=
        SparseMemory.read_lt_of_normalized hm _
      have hv : m.read (m.read (a % 2 ^ w)) < 2 ^ w :=
        SparseMemory.read_lt_of_normalized hm _
      simpa [OperandEvalLabel, operandEvalProgram, operandEvalStartCfg, operandArgument,
        embedOperandReturnCfg, operandEvalBound, operandWordValue,
        sparseValue, Op.value, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hv] using
        indirectOperand_correct a hN w accumulator m hm returnLabel right
          state base

theorem transport_iterate_operand_right {N : Nat} {R : Type}
    (o : Op) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    {steps : Nat}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)}
    (hrun : ((fun x => x.bind (TM2.step right))^[steps])
      (some c) = some d) :
    ((fun x => x.bind (TM2.step
      (operandEvalProgram o returnLabel right)))^[steps])
      (some (embedOperandReturnCfg o c)) =
    some (embedOperandReturnCfg o d) := by
  cases o with
  | lit n =>
      simpa [OperandEvalLabel, operandEvalProgram, embedOperandReturnCfg] using
        transport_iterate_literal_right returnLabel right hrun
  | mem a =>
      simpa [OperandEvalLabel, operandEvalProgram, embedOperandReturnCfg] using
        transport_iterate_direct_right returnLabel right hrun
  | ind a =>
      simpa [OperandEvalLabel, operandEvalProgram, embedOperandReturnCfg] using
        transport_iterate_indirect_right returnLabel right hrun

end Lax51Proofs.RamToTM
end

-- Module 341/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMAccumulatorInstallPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev AccInstallTailLabel (R : Type) := Sum SymbolMoveLabel R
abbrev AccInstallLabel (R : Type) := Sum SymbolMoveLabel (AccInstallTailLabel R)

def accInstallTailProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    AccInstallTailLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (AccInstallTailLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def accInstallProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    AccInstallLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (AccInstallLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (accInstallTailProgram returnLabel right)

def accInstallBase (old value : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => old.map SparseSymbol.bit
  | .work0 => value.reverse.map SparseSymbol.bit
  | .work1 | .work2 | .work3 | .work4
  | .work5 | .work6 | .work7 => []
  | k => base k

def accInstallClearedBase (old value : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .work0 => value.reverse.map SparseSymbol.bit
  | .work7 => old.reverse.map SparseSymbol.bit
  | .accumulator | .work1 | .work2 | .work3
  | .work4 | .work5 | .work6 => []
  | k => base k

theorem accInstall_clear_bridge {R : Type} (old value : List Bool)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      InterpreterMacroState.moveLens
      (Sum.inl SymbolMoveLabel.loop : AccInstallTailLabel R)
      (symbolMoveLocalCfg .done [] (old.reverse.map SparseSymbol.bit))
      default (accInstallBase old value base) =
    lensRenamedCfg (Λx := R)
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop
        (value.reverse.map SparseSymbol.bit) [])
      default (accInstallClearedBase old value base) := by
  simp [phaseReturnCfg, lensRenamedCfg, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, accInstallBase, accInstallClearedBase]
  funext k
  cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveStacks, accInstallBase,
    accInstallClearedBase]

def accInstallFinalCfg {R : Type} (returnLabel : R)
    (old value : List Bool) (base : CoreStack → List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (AccInstallLabel R) InterpreterMacroState :=
  mapLabelCfg (fun l : AccInstallTailLabel R => Sum.inr l)
    (mapLabelCfg (fun l : R => Sum.inr l)
      (phaseReturnCfg
        (symbolMoveCoreRenaming .work0 .accumulator (by decide))
        InterpreterMacroState.moveLens returnLabel
        (symbolMoveLocalCfg .done [] (value.map SparseSymbol.bit))
        default (accInstallClearedBase old value base)))

theorem accInstall_correct {R : Type} (returnLabel : R)
    (rightProgram : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState)
    (old value : List Bool) (hlen : old.length = value.length)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (accInstallProgram returnLabel rightProgram)))^[
        2 * old.length + 4])
      (some (lensRenamedCfg
        (symbolMoveCoreRenaming .accumulator .work7 (by decide))
        InterpreterMacroState.moveLens
        (symbolMoveLocalCfg .loop (old.map SparseSymbol.bit) [])
        default (accInstallBase old value base))) =
    some (accInstallFinalCfg returnLabel old value base) := by
  let clearMove := symbolMoveCoreRenaming .accumulator .work7 (by decide)
  let installMove := symbolMoveCoreRenaming .work0 .accumulator (by decide)
  have h₁ := run_lensPhase_to_right clearMove
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (accInstallTailProgram returnLabel rightProgram)
    (symbolMoveLocal_correct (old.map SparseSymbol.bit) []) rfl
    default (accInstallBase old value base)
  simp only [List.length_map, List.append_nil] at h₁
  rw [show (old.map SparseSymbol.bit).reverse =
      old.reverse.map SparseSymbol.bit by simp] at h₁
  rw [accInstall_clear_bridge (R := R) old value base] at h₁
  have h₂ := run_lensPhase_to_right installMove
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    returnLabel rightProgram
    (symbolMoveLocal_correct (value.reverse.map SparseSymbol.bit) []) rfl
    default (accInstallClearedBase old value base)
  simp only [List.length_map, List.length_reverse, List.append_nil] at h₂
  simp only [List.map_reverse, List.reverse_reverse] at h₂
  have h₂' :
      ((fun o => o.bind (TM2.step
        (accInstallTailProgram returnLabel rightProgram)))^[
          value.length + 2])
        (some (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .accumulator (by decide))
          InterpreterMacroState.moveLens
          (symbolMoveLocalCfg .loop
            (value.reverse.map SparseSymbol.bit) [])
          default (accInstallClearedBase old value base))) =
      some (mapLabelCfg (fun l : R => Sum.inr l)
        (phaseReturnCfg
          (symbolMoveCoreRenaming .work0 .accumulator (by decide))
          InterpreterMacroState.moveLens returnLabel
          (symbolMoveLocalCfg .done [] (value.map SparseSymbol.bit))
          default (accInstallClearedBase old value base))) := by
    simpa [accInstallTailProgram, installMove] using h₂
  have h := chain_liftRightProgram
    (lensPhaseLeft clearMove InterpreterMacroState.moveLens
      symbolMoveCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
    (accInstallTailProgram returnLabel rightProgram) h₁ h₂'
  have htime : 2 * old.length + 4 =
      (old.length + 2) + (value.length + 2) := by omega
  rw [htime]
  simpa [accInstallProgram, accInstallFinalCfg, clearMove] using h

theorem loadPipeline_fixed_correct {R : Type} (returnLabel : R)
    (rightProgram : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState)
    (w accumulator value : ℕ)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (accInstallProgram returnLabel rightProgram)))^[2 * w + 4])
      (some (lensRenamedCfg
        (symbolMoveCoreRenaming .accumulator .work7 (by decide))
        InterpreterMacroState.moveLens
        (symbolMoveLocalCfg .loop
          ((fixedBits w accumulator).map SparseSymbol.bit) [])
        default
        (accInstallBase (fixedBits w accumulator) (fixedBits w value) base))) =
    some (accInstallFinalCfg returnLabel
      (fixedBits w accumulator) (fixedBits w value) base) := by
  simpa using accInstall_correct returnLabel rightProgram
    (fixedBits w accumulator) (fixedBits w value) (by simp) base

end Lax51Proofs.RamToTM
end

-- Module 342/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullLoadMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev ClosedAccInstallLabel := AccInstallLabel Unit

def closedAccInstallProgram : ClosedAccInstallLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) ClosedAccInstallLabel
      InterpreterMacroState :=
  accInstallProgram () (fun _ => .halt)

def closedAccInstallDone : ClosedAccInstallLabel :=
  Sum.inr (Sum.inr ())

@[simp] theorem closedAccInstallProgram_done :
    closedAccInstallProgram closedAccInstallDone = .halt := rfl

abbrev FullLoadFinishLabel (R : Type) := Sum DiscardLabel R
abbrev FullLoadLabel (R : Type) :=
  Sum ClosedAccInstallLabel (FullLoadFinishLabel R)

def fullLoadFinishProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullLoadFinishLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullLoadFinishLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work7)
      FullInterpreterState.moveLens discardProgram .done returnLabel)
    right

def fullLoadProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullLoadLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullLoadLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft coreIdentityRenaming FullInterpreterState.macroLens
      closedAccInstallProgram closedAccInstallDone
      (Sum.inl DiscardLabel.loop))
    (fullLoadFinishProgram returnLabel right)

theorem accInstall_discard_bridge {N : Nat} {R : Type}
    (w old value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N)
    (ambientStacks : CoreStack -> List SparseSymbol) :
    phaseReturnCfg coreIdentityRenaming FullInterpreterState.macroLens
      (Sum.inl DiscardLabel.loop : FullLoadFinishLabel R)
      (accInstallFinalCfg () (fixedBits w old) (fixedBits w value)
        (operandBoundaryBase w old m base))
      ambient ambientStacks =
    lensRenamedCfg (discardCoreRenaming .work7)
        FullInterpreterState.moveLens
        (discardCfg .loop
          ((fixedBits w old).reverse.map SparseSymbol.bit))
        (FullInterpreterState.macroLens.put ambient
          (accInstallFinalCfg () (fixedBits w old) (fixedBits w value)
            (operandBoundaryBase w old m base)).var)
        (operandBoundaryBase w value m base) := by
  dsimp [accInstallFinalCfg]
  simp [phaseReturnCfg, accInstallFinalCfg, lensRenamedCfg,
    coreIdentityRenaming, renamedStacks_coreIdentity,
    discardCoreRenaming, discardCfg, discardStacks,
    accInstallClearedBase, operandBoundaryBase,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, renamedStacks, List.map_reverse]
  constructor
  · rfl
  · funext k
    cases k <;> simp [accInstallFinalCfg, accInstallClearedBase,
      operandBoundaryBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      symbolMoveLocalCfg, symbolMoveStacks, renamedStacks, List.map_reverse]
      <;> rfl

theorem discard_loadReturn_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w old value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg (discardCoreRenaming .work7)
      FullInterpreterState.moveLens returnLabel
      (discardCfg .done []) state (operandBoundaryBase w value m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (operandBoundaryBase w value m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    discardCoreRenaming, discardCfg, discardStacks, renamedStacks,
    operandBoundaryBase]
  funext k
  cases k <;> rfl

theorem fullLoadMacro_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w old value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N) :
    let initialLocal := lensRenamedCfg (Λx := AccInstallTailLabel Unit)
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop
        ((fixedBits w old).map SparseSymbol.bit) [])
      default
      (accInstallBase (fixedBits w old) (fixedBits w value)
        (operandBoundaryBase w old m base))
    ∃ finalState,
      ((fun o => o.bind (TM2.step
        (fullLoadProgram returnLabel right)))^[3 * w + 7])
        (some (lensRenamedCfg coreIdentityRenaming
          FullInterpreterState.macroLens initialLocal ambient
          (operandResultBase w old value m base))) =
      some (mapLabelCfg (fun l : FullLoadFinishLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
          (cleanReturnCfg returnLabel finalState
            (operandBoundaryBase w value m base)))) := by
  dsimp only
  let initialLocal := lensRenamedCfg (Λx := AccInstallTailLabel Unit)
    (symbolMoveCoreRenaming .accumulator .work7 (by decide))
    InterpreterMacroState.moveLens
    (symbolMoveLocalCfg .loop
      ((fixedBits w old).map SparseSymbol.bit) [])
    default
    (accInstallBase (fixedBits w old) (fixedBits w value)
      (operandBoundaryBase w old m base))
  have hsmall := loadPipeline_fixed_correct () (fun _ => .halt)
    w old value (operandBoundaryBase w old m base)
  have hacc := run_lensPhase_to_right coreIdentityRenaming
    FullInterpreterState.macroLens closedAccInstallProgram
    closedAccInstallDone closedAccInstallProgram_done
    (Sum.inl DiscardLabel.loop) (fullLoadFinishProgram returnLabel right)
    hsmall rfl ambient (operandResultBase w old value m base)
  rw [accInstall_discard_bridge (R := R) w old value m base ambient
    (operandResultBase w old value m base)] at hacc
  let stateAfterAcc := FullInterpreterState.macroLens.put ambient
    (accInstallFinalCfg () (fixedBits w old) (fixedBits w value)
      (operandBoundaryBase w old m base)).var
  have hdiscard := run_lensPhase_to_right
    (discardCoreRenaming .work7) FullInterpreterState.moveLens
    discardProgram .done (by rfl) returnLabel right
    (discard_correct
      ((fixedBits w old).reverse.map SparseSymbol.bit)) rfl
    stateAfterAcc (operandBoundaryBase w value m base)
  simp only [List.length_map, List.length_reverse, fixedBits_length] at hdiscard
  rw [discard_loadReturn_bridge returnLabel w old value m base stateAfterAcc]
    at hdiscard
  have hchain := chain_liftRightProgram
    (lensPhaseLeft coreIdentityRenaming FullInterpreterState.macroLens
      closedAccInstallProgram closedAccInstallDone
      (Sum.inl DiscardLabel.loop))
    (fullLoadFinishProgram returnLabel right) hacc hdiscard
  refine ⟨FullInterpreterState.moveLens.put stateAfterAcc default, ?_⟩
  have htime : 3 * w + 7 = (2 * w + 4 + 1) + (w + 1 + 1) := by omega
  rw [htime]
  simpa [fullLoadProgram, initialLocal, stateAfterAcc] using hchain

end Lax51Proofs.RamToTM
end

-- Module 343/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLoadInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive LoadResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev LoadInstructionTailLabel (R : Type) :=
  Sum LoadResetLabel (FullLoadLabel R)

abbrev LoadInstructionLabel (o : Op) (R : Type) :=
  OperandEvalLabel o (LoadInstructionTailLabel R)

def loadResetProgram {N : Nat} {R : Type} : LoadResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (LoadInstructionTailLabel R) (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.macroLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl (Sum.inl SymbolMoveLabel.loop))

def loadInstructionTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    LoadInstructionTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (LoadInstructionTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram loadResetProgram (fullLoadProgram returnLabel right)

def loadInstructionProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    LoadInstructionLabel o R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (LoadInstructionLabel o R)
      (FullInterpreterState N) :=
  operandEvalProgram o (Sum.inl LoadResetLabel.reset)
    (loadInstructionTailProgram returnLabel right)

def loadInitialLocal (w old value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      ClosedAccInstallLabel InterpreterMacroState :=
  lensRenamedCfg (Λx := AccInstallTailLabel Unit)
    (symbolMoveCoreRenaming .accumulator .work7 (by decide))
    InterpreterMacroState.moveLens
    (symbolMoveLocalCfg .loop ((fixedBits w old).map SparseSymbol.bit) [])
    default
    (accInstallBase (fixedBits w old) (fixedBits w value)
      (operandBoundaryBase w old m base))

theorem loadReset_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w old value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (loadInstructionTailProgram returnLabel right)
      (cleanReturnCfg (Sum.inl LoadResetLabel.reset)
        state (operandResultBase w old value m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
        (loadInitialLocal w old value m base) state
        (operandResultBase w old value m base))) := by
  simp [loadInstructionTailProgram, loadResetProgram, cleanReturnCfg,
    mapLabelCfg, liftRightProgram, TM2.step, lensRenamedCfg,
    loadInitialLocal, coreIdentityRenaming, renamedStacks_coreIdentity]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [loadInitialLocal, lensRenamedCfg, renamedStacks,
        coreIdentityRenaming, accInstallBase, operandBoundaryBase,
        operandResultBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
        symbolMoveLocalCfg, symbolMoveStacks, List.map_reverse]

theorem chain_loadInstruction_iterations {X : Type} (step : X -> X)
    {a b c : X} {m n : Nat}
    (h1 : (step^[m]) a = b) (h2 : (step^[n]) b = c) :
    (step^[m + n]) a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

def loadInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 3 * w + 8

theorem loadInstruction_correct {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w old : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= loadInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (loadInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := LoadInstructionTailLabel R) o hN w old m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullLoadLabel R => Sum.inr l)
          (mapLabelCfg (fun l : FullLoadFinishLabel R => Sum.inr l)
            (mapLabelCfg (fun l : R => Sum.inr l)
              (cleanReturnCfg returnLabel finalState
                (operandBoundaryBase w (operandWordValue w o m) m base)))))) := by
  rcases operandEval_correct o hN w old m hm
      (Sum.inl LoadResetLabel.reset)
      (loadInstructionTailProgram returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  have hresetStep := loadReset_step returnLabel right w old
    (operandWordValue w o m) m base operandState
  have hreset :
      ((fun x => x.bind (TM2.step
        (loadInstructionTailProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl LoadResetLabel.reset)
          operandState
          (operandResultBase w old (operandWordValue w o m) m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg coreIdentityRenaming
          FullInterpreterState.macroLens
          (loadInitialLocal w old (operandWordValue w o m) m base)
          operandState
          (operandResultBase w old (operandWordValue w o m) m base))) := by
    simpa using hresetStep
  rcases fullLoadMacro_correct returnLabel right w old
      (operandWordValue w o m) m base operandState with
    ⟨loadState, hload⟩
  have htail := chain_liftRightProgram loadResetProgram
    (fullLoadProgram returnLabel right) hreset hload
  have hlift := transport_iterate_operand_right o
    (Sum.inl LoadResetLabel.reset)
    (loadInstructionTailProgram returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (LoadInstructionLabel o R) (FullInterpreterState N)) =>
      x.bind (TM2.step (loadInstructionProgram o returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (1 + (3 * w + 7)), ?_, loadState, ?_⟩
  · simp [loadInstructionBound]
    omega
  · simpa [loadInstructionProgram, loadInstructionTailProgram] using hchain

end Lax51Proofs.RamToTM
end

-- Module 344/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMAddInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive AddResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev AddInstructionTailLabel (R : Type) :=
  Sum AddResetLabel (FullAddPhaseLabel R)

abbrev AddInstructionLabel (o : Op) (R : Type) :=
  OperandEvalLabel o (AddInstructionTailLabel R)

def addResetProgram {N : Nat} {R : Type} : AddResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (AddInstructionTailLabel R) (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.macroLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl (Sum.inl SymbolMoveLabel.loop))

def addInstructionTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    AddInstructionTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (AddInstructionTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram addResetProgram (fullAddPhaseProgram returnLabel right)

def addInstructionProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    AddInstructionLabel o R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (AddInstructionLabel o R)
      (FullInterpreterState N) :=
  operandEvalProgram o (Sum.inl AddResetLabel.reset)
    (addInstructionTailProgram returnLabel right)

theorem addReset_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (addInstructionTailProgram returnLabel right)
      (cleanReturnCfg (Sum.inl AddResetLabel.reset)
        state (operandResultBase w a b m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
        (addInitialLocal w a b m base) state
        (operandResultBase w a b m base))) := by
  simp [addInstructionTailProgram, addResetProgram, cleanReturnCfg,
    mapLabelCfg, liftRightProgram, TM2.step, lensRenamedCfg,
    addInitialLocal, coreIdentityRenaming]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [addInitialLocal, lensRenamedCfg, renamedStacks,
        coreIdentityRenaming, addPipelineBase, operandBoundaryBase,
        operandResultBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
        symbolMoveLocalCfg, symbolMoveStacks, List.map_reverse]

def addInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 3 * w + 8

theorem addInstruction_correct {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= addInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (addInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := AddInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullAddPhaseLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w
                ((a + operandWordValue w o m) % 2 ^ w) m base))))) := by
  rcases operandEval_correct o hN w a m hm
      (Sum.inl AddResetLabel.reset)
      (addInstructionTailProgram returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  have hresetStep := addReset_step returnLabel right w a
    (operandWordValue w o m) m base operandState
  have hreset :
      ((fun x => x.bind (TM2.step
        (addInstructionTailProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl AddResetLabel.reset)
          operandState
          (operandResultBase w a (operandWordValue w o m) m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
          (addInitialLocal w a (operandWordValue w o m) m base)
          operandState
          (operandResultBase w a (operandWordValue w o m) m base))) := by
    simpa using hresetStep
  rcases fullAddPhase_correct returnLabel right w a
      (operandWordValue w o m) m base operandState with
    ⟨addState, hadd⟩
  have htail := chain_liftRightProgram addResetProgram
    (fullAddPhaseProgram returnLabel right) hreset hadd
  have hlift := transport_iterate_operand_right o
    (Sum.inl AddResetLabel.reset)
    (addInstructionTailProgram returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (AddInstructionLabel o R) (FullInterpreterState N)) =>
      x.bind (TM2.step (addInstructionProgram o returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (1 + (3 * w + 7)), ?_, addState, ?_⟩
  · simp [addInstructionBound]
    omega
  · simpa [addInstructionProgram, addInstructionTailProgram] using hchain

end Lax51Proofs.RamToTM
end

-- Module 345/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMZipPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

private theorem iterate_two_more_m0344 {X : Type} (f : X → X) (n : ℕ)
    {x y : X} (h : (f^[n]) (f (f x)) = y) :
    (f^[n + 2]) x = y := by
  rw [show n + 2 = (n + 1) + 1 by omega,
    Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact h

private theorem zipBits_length_of_eq (f : Bool → Bool → Bool)
    {left right : List Bool} (h : left.length = right.length) :
    (zipBits f left right).length = left.length := by
  induction left generalizing right with
  | nil => simp [zipBits]
  | cons a left ih =>
      cases right with
      | nil => simp at h
      | cons b right =>
          have htail : left.length = right.length := by simpa using h
          simp [zipBits, ih htail]

abbrev ZipFinishLabel (R : Type) := Sum SymbolMoveLabel R
abbrev ZipTailLabel (R : Type) := Sum AddLabel (ZipFinishLabel R)
abbrev ZipPipelineLabel (R : Type) := Sum SymbolMoveLabel (ZipTailLabel R)

def zipResultMoveProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    ZipFinishLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (ZipFinishLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def zipTailProgram {R : Type} (f : Bool → Bool → Bool) (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    ZipTailLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (ZipTailLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft binaryCoreRenaming InterpreterMacroState.zipLens
      (sparseZipCoreProgram f) .done (Sum.inl .loop))
    (zipResultMoveProgram returnLabel right)

def zipPipelineProgram {R : Type} (f : Bool → Bool → Bool) (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    ZipPipelineLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (ZipPipelineLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done (Sum.inl .loop))
    (zipTailProgram f returnLabel right)

def zipPipelineBase (left : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => left.map SparseSymbol.bit
  | .work0 | .work1 | .work2 | .work3
  | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

theorem moveOperand_zip_bridge {R : Type} (f : Bool → Bool → Bool)
    (left rightBits : List Bool)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens
      (Sum.inl AddLabel.loop : ZipTailLabel R)
      (symbolMoveLocalCfg .done [] (rightBits.map SparseSymbol.bit))
      default (zipPipelineBase left base) =
    lensRenamedCfg (Λx := ZipFinishLabel R) binaryCoreRenaming
      InterpreterMacroState.zipLens
      (sparseZipLocalCfg f left rightBits []) default
      (zipPipelineBase left base) := by
  simp [phaseReturnCfg, lensRenamedCfg,
    zipPipelineBase, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, binaryCoreRenaming, binaryCoreDecode,
    symbolMoveLocalCfg, sparseZipLocalCfg, symbolMoveStacks,
    mapAlphabetStacks, addStackFamily]
  constructor
  · rfl
  · funext k
    cases k <;> first | rfl | simp [renamedStacks, binaryCoreRenaming,
      binaryCoreDecode, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      mapAlphabetStacks, addStackFamily, symbolMoveStacks, List.map_reverse,
      sparseBitEncode, Function.update]

def zipAfterState (left rightBits : List Bool) : InterpreterMacroState :=
  InterpreterMacroState.zipLens.put default
    ⟨none, none⟩

theorem zip_resultMove_bridge {R : Type} (f : Bool → Bool → Bool)
    (left rightBits : List Bool)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg binaryCoreRenaming InterpreterMacroState.zipLens
      (Sum.inl SymbolMoveLabel.loop : ZipFinishLabel R)
      (sparseZipLocalDoneCfg f (zipBits f left rightBits).reverse)
      default (zipPipelineBase left base) =
    lensRenamedCfg (Λx := R)
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop
        ((zipBits f left rightBits).reverse.map SparseSymbol.bit) [])
      (zipAfterState left rightBits) (zipPipelineBase left base) := by
  simp [phaseReturnCfg, lensRenamedCfg,
    zipAfterState, zipPipelineBase, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, binaryCoreRenaming, binaryCoreDecode,
    symbolMoveLocalCfg, sparseZipLocalDoneCfg, symbolMoveStacks,
    mapAlphabetStacks, addStackFamily]
  constructor
  · rfl
  · funext k
    cases k <;> first | rfl | simp [renamedStacks, binaryCoreRenaming,
      binaryCoreDecode, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      mapAlphabetStacks, addStackFamily, symbolMoveStacks, List.map_reverse,
      sparseBitEncode, Function.update]

theorem zipPipeline_correct {R : Type} (f : Bool → Bool → Bool)
    (returnLabel : R)
    (rightProgram : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState)
    (left rightBits : List Bool) (hlen : left.length = rightBits.length)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step (zipPipelineProgram f returnLabel rightProgram)))^[
      3 * left.length + 6])
      (some (lensRenamedCfg
        (symbolMoveCoreRenaming .work0 .work1 (by decide))
        InterpreterMacroState.moveLens
        (symbolMoveLocalCfg .loop (rightBits.reverse.map SparseSymbol.bit) [])
        default (zipPipelineBase left base))) =
    some (mapLabelCfg (fun l : ZipTailLabel R => Sum.inr l)
      (mapLabelCfg (fun l : ZipFinishLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
      (phaseReturnCfg
        (symbolMoveCoreRenaming .work0 .accumulator (by decide))
        InterpreterMacroState.moveLens returnLabel
        (symbolMoveLocalCfg .done []
          ((zipBits f left rightBits).map SparseSymbol.bit))
        (zipAfterState left rightBits) (zipPipelineBase left base))))) := by
  let moveToOperand := symbolMoveCoreRenaming .work0 .work1 (by decide)
  let moveToAccumulator := symbolMoveCoreRenaming .work0 .accumulator (by decide)
  have h₁ := run_lensPhase_to_right moveToOperand
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl AddLabel.loop) (zipTailProgram f returnLabel rightProgram)
    (symbolMoveLocal_correct (rightBits.reverse.map SparseSymbol.bit) []) rfl
    default (zipPipelineBase left base)
  simp only [List.length_map, List.length_reverse] at h₁
  simp only [List.append_nil] at h₁
  dsimp [moveToOperand] at h₁
  rw [show (rightBits.reverse.map SparseSymbol.bit).reverse =
      rightBits.map SparseSymbol.bit by simp] at h₁
  rw [moveOperand_zip_bridge (R := R) f left rightBits base] at h₁
  have h₁' := iterate_two_more_m0344
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (ZipPipelineLabel R) InterpreterMacroState) =>
      o.bind (TM2.step (zipPipelineProgram f returnLabel rightProgram)))
    rightBits.length
    (x := some (lensRenamedCfg
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop (rightBits.reverse.map SparseSymbol.bit) [])
      default (zipPipelineBase left base))) h₁
  have h₂ := run_lensPhase_to_right binaryCoreRenaming
    InterpreterMacroState.zipLens (sparseZipCoreProgram f) .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (zipResultMoveProgram returnLabel rightProgram)
    (sparseZipLocal_correct f left rightBits [] hlen) rfl
    default (zipPipelineBase left base)
  simp only [List.append_nil] at h₂
  rw [zip_resultMove_bridge (R := R) f left rightBits base] at h₂
  have h₃ := run_lensPhase_to_right moveToAccumulator
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    returnLabel rightProgram
    (symbolMoveLocal_correct
      ((zipBits f left rightBits).reverse.map SparseSymbol.bit) []) rfl
    (zipAfterState left rightBits) (zipPipelineBase left base)
  simp only [List.length_map, List.length_reverse] at h₃
  simp only [List.append_nil] at h₃
  simp only [List.map_reverse, List.reverse_reverse] at h₃
  have h₃raw := h₃
  have h₃' :
      ((fun o => o.bind (TM2.step
        (zipResultMoveProgram returnLabel rightProgram)))^[
          (zipBits f left rightBits).length + 2])
        (some (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .accumulator (by decide))
          InterpreterMacroState.moveLens
          (symbolMoveLocalCfg .loop
            ((zipBits f left rightBits).reverse.map SparseSymbol.bit) [])
          (zipAfterState left rightBits) (zipPipelineBase left base))) =
        some (mapLabelCfg (fun l : R => Sum.inr l)
          (phaseReturnCfg
            (symbolMoveCoreRenaming .work0 .accumulator (by decide))
            InterpreterMacroState.moveLens returnLabel
            (symbolMoveLocalCfg .done []
              ((zipBits f left rightBits).map SparseSymbol.bit))
            (zipAfterState left rightBits) (zipPipelineBase left base))) := by
    simpa [zipResultMoveProgram, moveToAccumulator,
      List.map_reverse] using h₃raw
  have h₂₃ := chain_liftRightProgram
    (lensPhaseLeft binaryCoreRenaming InterpreterMacroState.zipLens
      (sparseZipCoreProgram f) .done (Sum.inl SymbolMoveLabel.loop))
    (zipResultMoveProgram returnLabel rightProgram) h₂ h₃'
  have h := chain_liftRightProgram
    (lensPhaseLeft moveToOperand InterpreterMacroState.moveLens
      symbolMoveCoreProgram .done (Sum.inl AddLabel.loop))
    (zipTailProgram f returnLabel rightProgram) h₁' h₂₃
  have hadd : (zipBits f left rightBits).length = left.length :=
    zipBits_length_of_eq f hlen
  rw [hadd] at h
  have htime : 3 * left.length + 6 =
      rightBits.length + 2 + (left.length + 1 + 1 + (left.length + 2)) := by
    omega
  rw [htime]
  simpa [zipPipelineProgram, moveToOperand] using h

end Lax51Proofs.RamToTM
end

-- Module 346/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullZipMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev ClosedZipLabel := ZipPipelineLabel Unit

def closedZipProgram (f : Bool -> Bool -> Bool) : ClosedZipLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) ClosedZipLabel
      InterpreterMacroState :=
  zipPipelineProgram f () (fun _ => .halt)

def closedZipDone : ClosedZipLabel :=
  Sum.inr (Sum.inr (Sum.inr ()))

@[simp] theorem closedZipProgram_done (f : Bool -> Bool -> Bool) :
    closedZipProgram f closedZipDone = .halt := rfl

abbrev FullZipPhaseLabel (R : Type) := Sum ClosedZipLabel R

def fullZipPhaseProgram {N : Nat} {R : Type}
    (f : Bool -> Bool -> Bool) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullZipPhaseLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullZipPhaseLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft coreIdentityRenaming FullInterpreterState.macroLens
      (closedZipProgram f) closedZipDone returnLabel)
    right

def zipInitialLocal (f : Bool -> Bool -> Bool) (w a b : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      ClosedZipLabel InterpreterMacroState :=
  lensRenamedCfg (Λx := ZipTailLabel Unit)
    (symbolMoveCoreRenaming .work0 .work1 (by decide))
    InterpreterMacroState.moveLens
    (symbolMoveLocalCfg .loop
      ((fixedBits w b).reverse.map SparseSymbol.bit) [])
    default (zipPipelineBase (fixedBits w a)
      (operandBoundaryBase w a m base))

def zipFinalLocal (f : Bool -> Bool -> Bool) (w a b : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      ClosedZipLabel InterpreterMacroState :=
  mapLabelCfg (fun l : ZipTailLabel Unit => Sum.inr l)
    (mapLabelCfg (fun l : ZipFinishLabel Unit => Sum.inr l)
      (mapLabelCfg (fun l : Unit => Sum.inr l)
        (phaseReturnCfg
          (symbolMoveCoreRenaming .work0 .accumulator (by decide))
          InterpreterMacroState.moveLens ()
          (symbolMoveLocalCfg .done []
            ((zipBits f (fixedBits w a) (fixedBits w b)).map
              SparseSymbol.bit))
          (zipAfterState (fixedBits w a) (fixedBits w b))
          (zipPipelineBase (fixedBits w a)
            (operandBoundaryBase w a m base)))))

theorem zipPhase_return_bridge {N : Nat} {R : Type}
    (f : Bool -> Bool -> Bool) (w a b result : Nat)
    (hresult : fixedBits w result =
      zipBits f (fixedBits w a) (fixedBits w b))
    (returnLabel : R) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N)
    (ambientStacks : CoreStack -> List SparseSymbol) :
    phaseReturnCfg coreIdentityRenaming FullInterpreterState.macroLens
      returnLabel (zipFinalLocal f w a b m base) ambient ambientStacks =
    cleanReturnCfg returnLabel
      (FullInterpreterState.macroLens.put ambient
        (zipFinalLocal f w a b m base).var)
      (operandBoundaryBase w (result % 2 ^ w) m base) := by
  dsimp [zipFinalLocal]
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    coreIdentityRenaming, zipPipelineBase, operandBoundaryBase,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, renamedStacks, fixedBits_mod_word, ← hresult]
  funext k
  cases k <;> simp [zipPipelineBase, operandBoundaryBase,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, renamedStacks, fixedBits_mod_word, ← hresult]

theorem fullZipPhase_correct {N : Nat} {R : Type}
    (f : Bool -> Bool -> Bool) (w a b result : Nat)
    (hresult : fixedBits w result =
      zipBits f (fixedBits w a) (fixedBits w b))
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step
        (fullZipPhaseProgram f returnLabel right)))^[3 * w + 7])
        (some (lensRenamedCfg coreIdentityRenaming
          FullInterpreterState.macroLens (zipInitialLocal f w a b m base)
          ambient (operandResultBase w a b m base))) =
      some (mapLabelCfg Sum.inr
        (cleanReturnCfg returnLabel finalState
          (operandBoundaryBase w (result % 2 ^ w) m base))) := by
  have hsmall := zipPipeline_correct f () (fun _ => .halt)
    (fixedBits w a) (fixedBits w b) (by simp)
    (operandBoundaryBase w a m base)
  change _ = some (zipFinalLocal f w a b m base) at hsmall
  have h := run_lensPhase_to_right coreIdentityRenaming
    FullInterpreterState.macroLens (closedZipProgram f) closedZipDone
    (closedZipProgram_done f) returnLabel right hsmall rfl ambient
    (operandResultBase w a b m base)
  rw [zipPhase_return_bridge f w a b result hresult returnLabel m base
    ambient (operandResultBase w a b m base)] at h
  refine ⟨FullInterpreterState.macroLens.put ambient
    (zipFinalLocal f w a b m base).var, ?_⟩
  simpa [fullZipPhaseProgram, zipInitialLocal] using h

end Lax51Proofs.RamToTM
end

-- Module 347/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMZipInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive ZipResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev ZipInstructionTailLabel (R : Type) :=
  Sum ZipResetLabel (FullZipPhaseLabel R)

abbrev ZipInstructionLabel (o : Op) (R : Type) :=
  OperandEvalLabel o (ZipInstructionTailLabel R)

def zipResetProgram {N : Nat} {R : Type} : ZipResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (ZipInstructionTailLabel R) (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.macroLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl (Sum.inl SymbolMoveLabel.loop))

def zipInstructionTailProgram {N : Nat} {R : Type}
    (f : Bool -> Bool -> Bool) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ZipInstructionTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ZipInstructionTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram zipResetProgram (fullZipPhaseProgram f returnLabel right)

def zipInstructionProgram {N : Nat} {R : Type} (f : Bool -> Bool -> Bool)
    (o : Op) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ZipInstructionLabel o R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ZipInstructionLabel o R)
      (FullInterpreterState N) :=
  operandEvalProgram o (Sum.inl ZipResetLabel.reset)
    (zipInstructionTailProgram f returnLabel right)

theorem zipReset_step {N : Nat} {R : Type}
    (f : Bool -> Bool -> Bool) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (zipInstructionTailProgram f returnLabel right)
      (cleanReturnCfg (Sum.inl ZipResetLabel.reset)
        state (operandResultBase w a b m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
        (zipInitialLocal f w a b m base) state
        (operandResultBase w a b m base))) := by
  simp [zipInstructionTailProgram, zipResetProgram, cleanReturnCfg,
    mapLabelCfg, liftRightProgram, TM2.step, lensRenamedCfg,
    zipInitialLocal, coreIdentityRenaming]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [zipInitialLocal, lensRenamedCfg, renamedStacks,
        coreIdentityRenaming, zipPipelineBase, operandBoundaryBase,
        operandResultBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
        symbolMoveLocalCfg, symbolMoveStacks, List.map_reverse]

def zipInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 3 * w + 8

theorem zipInstruction_correct {N : Nat} {R : Type}
    (f : Bool -> Bool -> Bool) (o : Op) (hN : operandArgument o <= N)
    (w a result : Nat) (m : SparseMemory)
    (hresult : fixedBits w result =
      zipBits f (fixedBits w a) (fixedBits w (operandWordValue w o m)))
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= zipInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (zipInstructionProgram f o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := ZipInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullZipPhaseLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w (result % 2 ^ w) m base))))) := by
  rcases operandEval_correct o hN w a m hm
      (Sum.inl ZipResetLabel.reset)
      (zipInstructionTailProgram f returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  have hresetStep := zipReset_step f returnLabel right w a
    (operandWordValue w o m) m base operandState
  have hreset :
      ((fun x => x.bind (TM2.step
        (zipInstructionTailProgram f returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl ZipResetLabel.reset)
          operandState
          (operandResultBase w a (operandWordValue w o m) m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
          (zipInitialLocal f w a (operandWordValue w o m) m base)
          operandState
          (operandResultBase w a (operandWordValue w o m) m base))) := by
    simpa using hresetStep
  rcases fullZipPhase_correct f w a (operandWordValue w o m) result hresult
      returnLabel right m base operandState with ⟨zipState, hzip⟩
  have htail := chain_liftRightProgram zipResetProgram
    (fullZipPhaseProgram f returnLabel right) hreset hzip
  have hlift := transport_iterate_operand_right o
    (Sum.inl ZipResetLabel.reset)
    (zipInstructionTailProgram f returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (ZipInstructionLabel o R) (FullInterpreterState N)) =>
      x.bind (TM2.step (zipInstructionProgram f o returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (1 + (3 * w + 7)), ?_, zipState, ?_⟩
  · simp [zipInstructionBound]
    omega
  · simpa [zipInstructionProgram, zipInstructionTailProgram] using hchain

inductive BitwiseKind
  | and | or | xor | compl
  deriving DecidableEq, Fintype, Inhabited

def BitwiseKind.boolFn : BitwiseKind -> Bool -> Bool -> Bool
  | .and => fun a b => a && b
  | .or => fun a b => a || b
  | .xor => Bool.xor
  | .compl => fun a _ => !a

def BitwiseKind.natFn (w : Nat) : BitwiseKind -> Nat -> Nat -> Nat
  | .and => Nat.land
  | .or => Nat.lor
  | .xor => Nat.xor
  | .compl => fun a _ => 2 ^ w - 1 - a % 2 ^ w

theorem fixedBits_bitwiseKind (kind : BitwiseKind) (w a b : Nat) :
    fixedBits w (kind.natFn w a b) =
      zipBits kind.boolFn (fixedBits w a) (fixedBits w b) := by
  cases kind with
  | and => exact fixedBits_land w a b
  | or => exact fixedBits_lor w a b
  | xor => exact fixedBits_xor w a b
  | compl => exact fixedBits_complement w a b

def bitwiseInstructionProgram {N : Nat} {R : Type} (kind : BitwiseKind)
    (o : Op) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  zipInstructionProgram kind.boolFn o returnLabel right

theorem bitwiseInstruction_correct {N : Nat} {R : Type}
    (kind : BitwiseKind) (o : Op) (hN : operandArgument o <= N)
    (w a : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= zipInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (bitwiseInstructionProgram kind o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := ZipInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullZipPhaseLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w
                (kind.natFn w a (operandWordValue w o m) % 2 ^ w)
                m base))))) := by
  simpa [bitwiseInstructionProgram] using
    zipInstruction_correct kind.boolFn o hN w a
      (kind.natFn w a (operandWordValue w o m)) m
      (fixedBits_bitwiseKind kind w a (operandWordValue w o m))
      returnLabel right hm base state

end Lax51Proofs.RamToTM
end

-- Module 358/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCyclicEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

theorem chain_iterations {X : Type} (step : X -> X)
    {a b c : X} {m n : Nat}
    (h₁ : (step^[m]) a = b) (h₂ : (step^[n]) b = c) :
    (step^[m + n]) a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

@[simp] theorem mapLabelStmt_id
    {K Λ σ : Type} {α : K → Type} [DecidableEq K]
    (stmt : TM2.Stmt α Λ σ) :
    mapLabelStmt id stmt = stmt := by
  induction stmt <;> simp [mapLabelStmt, *]

theorem mapLabelStmt_comp
    {K Λ Λ' Λ'' σ : Type} {α : K → Type} [DecidableEq K]
    (second : Λ' -> Λ'') (first : Λ -> Λ')
    (stmt : TM2.Stmt α Λ σ) :
    mapLabelStmt second (mapLabelStmt first stmt) =
      mapLabelStmt (second ∘ first) stmt := by
  induction stmt <;> simp [mapLabelStmt, Function.comp_def, *]

@[simp] theorem mapLabelCfg_id
    {K Λ σ : Type} {α : K → Type} (cfg : TM2.Cfg α Λ σ) :
    mapLabelCfg id cfg = cfg := by
  cases cfg <;> simp [mapLabelCfg]

theorem step_mapLabelProgram_of_nonhalt
    {K Λ Λ' σ : Type} {α : K → Type} [DecidableEq K]
    (source : Λ -> TM2.Stmt α Λ σ)
    (target : Λ' -> TM2.Stmt α Λ' σ)
    (encode : Λ -> Λ')
    (c : TM2.Cfg α Λ σ)
    (hnonhalt : ∀ l, c.l = some l -> source l ≠ .halt)
    (hprogram : ∀ l, source l ≠ .halt ->
      target (encode l) = mapLabelStmt encode (source l)) :
    TM2.step target (mapLabelCfg encode c) =
      (TM2.step source c).map (mapLabelCfg encode) := by
  rcases c with ⟨label, state, tapes⟩
  cases label with
  | none => rfl
  | some label =>
      have hn := hnonhalt label rfl
      simp only [TM2.step, mapLabelCfg, Option.map_some]
      rw [hprogram label hn]
      exact congrArg some
        (stepAux_mapLabelStmt encode (source label) state tapes)

theorem step_mapLabelProgram
    {K Λ Λ' σ : Type} {α : K → Type} [DecidableEq K]
    (source : Λ -> TM2.Stmt α Λ σ)
    (target : Λ' -> TM2.Stmt α Λ' σ)
    (encode : Λ -> Λ')
    (hprogram : ∀ l, target (encode l) = mapLabelStmt encode (source l))
    (c : TM2.Cfg α Λ σ) :
    TM2.step target (mapLabelCfg encode c) =
      (TM2.step source c).map (mapLabelCfg encode) := by
  rcases c with ⟨label, state, tapes⟩
  cases label with
  | none => rfl
  | some label =>
      simp only [TM2.step, mapLabelCfg, Option.map_some]
      rw [hprogram label]
      exact congrArg some
        (stepAux_mapLabelStmt encode (source label) state tapes)

theorem iterate_mapLabelProgram
    {K Λ Λ' σ : Type} {α : K → Type} [DecidableEq K]
    (source : Λ -> TM2.Stmt α Λ σ)
    (target : Λ' -> TM2.Stmt α Λ' σ)
    (encode : Λ -> Λ')
    (hprogram : ∀ l, target (encode l) = mapLabelStmt encode (source l))
    (n : Nat) (c : TM2.Cfg α Λ σ) :
    ((fun x => x.bind (TM2.step target))^[n])
        (some (mapLabelCfg encode c)) =
      (((fun x => x.bind (TM2.step source))^[n]) (some c)).map
        (mapLabelCfg encode) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [Option.bind_some]
      rw [step_mapLabelProgram source target encode hprogram]
      cases hs : TM2.step source c with
      | none =>
          simp only [hs, Option.map_none]
          rw [iterate_optionBind_none, iterate_optionBind_none]
          rfl
      | some c' => simp only [hs, Option.map_some, Option.bind_some]; exact ih c'

theorem iterate_mapLabelProgram_until_exit
    {K Λ Λ' σ : Type} {α : K → Type} [DecidableEq K]
    (source : Λ -> TM2.Stmt α Λ σ)
    (target : Λ' -> TM2.Stmt α Λ' σ)
    (encode : Λ -> Λ')
    (hprogram : ∀ l, source l ≠ .halt ->
      target (encode l) = mapLabelStmt encode (source l))
    {n : Nat} {c d : TM2.Cfg α Λ σ}
    (hrun : ((fun x => x.bind (TM2.step source))^[n]) (some c) = some d)
    (hd : d.l.isSome) :
    ((fun x => x.bind (TM2.step target))^[n])
      (some (mapLabelCfg encode c)) =
    some (mapLabelCfg encode d) := by
  have hAvoid := avoidsHalts_of_reaches_labeled source hrun hd
  induction n generalizing c with
  | zero =>
      simp only [Function.iterate_zero_apply] at hrun ⊢
      exact congrArg (fun q => q.map (mapLabelCfg encode)) hrun
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hrun
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some] at hrun ⊢
      rw [step_mapLabelProgram_of_nonhalt source target encode c hAvoid.1 hprogram]
      cases hs : TM2.step source c with
      | none =>
          simp only [hs, Option.map_none, Option.bind_none] at hrun ⊢
          rw [iterate_optionBind_none] at hrun
          contradiction
      | some c' =>
          simp only [hs, Option.map_some, Option.bind_some] at hrun ⊢
          have hAvoid' : AvoidsHalts source n c' := by
            simpa [hs] using hAvoid.2
          exact ih hrun hAvoid'

end Lax51Proofs.RamToTM
end

