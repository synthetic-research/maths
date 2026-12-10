{` Booleans: negation, conjunction and exclusive or, with the laws that
parity arguments use, and the equality test beq. Equality of booleans is
decided by computation:
false. and true. are distinct (no_false_eq_true), and an identification
of booleans is proved by the constructor itself, as in true. : Id Bool
true. true.. Bool is a set (bool_is_set). `}

import "prelude"
import "id"
import "hlevel"

def bnot (a : Bool) : Bool ≔ match a [ true. ↦ false. | false. ↦ true. ]

def band (a b : Bool) : Bool ≔ match a [ true. ↦ b | false. ↦ false. ]

def bxor (a b : Bool) : Bool ≔ match a [ true. ↦ bnot b | false. ↦ b ]

def IsTrue (b : Bool) : Type ≔ match b [ true. ↦ Unit | false. ↦ Empty ]

{` IsTrue b is a proposition: Unit or Empty. `}
def is_true_prop (b : Bool) : IsProp (IsTrue b) ≔ match b [
| true. ↦ x y ↦ refl ()
| false. ↦ x ↦ match x [ ]]

def is_true_band (a b : Bool) (h : IsTrue a) (k : IsTrue b)
  : IsTrue (band a b)
  ≔ match a [ true. ↦ k | false. ↦ match h [ ] ]

def is_true_band_fst (a b : Bool) (h : IsTrue (band a b)) : IsTrue a
  ≔ match a [ true. ↦ () | false. ↦ match h [ ] ]

def is_true_band_snd (a b : Bool) (h : IsTrue (band a b)) : IsTrue b
  ≔ match a [ true. ↦ h | false. ↦ match h [ ] ]

{` A decision as a boolean: decide A B u is true when u answers A. It is
true exactly when A holds, if A and B exclude each other. `}
def decide (A B : Type) (u : Sum A B) : Bool ≔ match u [
| inl. _ ↦ true.
| inr. _ ↦ false.]

def decide_sound (A B : Type) (u : Sum A B) (h : IsTrue (decide A B u)) : A
  ≔ match u [ inl. a ↦ a | inr. _ ↦ match h [ ] ]

def decide_complete (A B : Type) (u : Sum A B) (a : A) (no : B → A → Empty)
  : IsTrue (decide A B u)
  ≔ match u [ inl. _ ↦ () | inr. b ↦ match no b a [ ] ]

def no_false_eq_true (p : Id Bool false. true.) : Empty
  ≔ tr Bool IsTrue true. false. (inv Bool false. true. p) ()

def no_true_eq_false (p : Id Bool true. false.) : Empty
  ≔ tr Bool IsTrue true. false. p ()

{` IsTrue b and b = true say the same: each gives the other
(is_true_from_id, id_from_is_true). Bool is a set, by encode–decode as
for Nat (bool_is_set), so b = true is a proposition, like IsTrue b. `}
def is_true_from_id (b : Bool) (e : Id Bool b true.) : IsTrue b
  ≔ tr Bool IsTrue true. b (inv Bool b true. e) ()

def id_from_is_true (b : Bool) (h : IsTrue b) : Id Bool b true. ≔ match b [
| true. ↦ true.
| false. ↦ match h [ ]]

def BoolCode (a b : Bool) : Type ≔ match a, b [
| true., true. ↦ Unit
| true., false. ↦ Empty
| false., true. ↦ Empty
| false., false. ↦ Unit]

def bool_encode (a b : Bool) (p : Id Bool a b) : BoolCode a b ≔ match p [
| true. ⤇ ()
| false. ⤇ ()]

def bool_decode (a b : Bool) (u : BoolCode a b) : Id Bool a b
  ≔ match a, b [
| true., true. ↦ true.
| true., false. ↦ match u [ ]
| false., true. ↦ match u [ ]
| false., false. ↦ false.]

def bool_code_prop (a b : Bool) : IsProp (BoolCode a b) ≔ match a, b [
| true., true. ↦ c d ↦ refl ()
| true., false. ↦ c ↦ match c [ ]
| false., true. ↦ c ↦ match c [ ]
| false., false. ↦ c d ↦ refl ()]

def bool_decode_encode (a b : Bool) (p : Id Bool a b)
  : Id (Id Bool a b) (bool_decode a b (bool_encode a b p)) p
  ≔ match p [ true. ⤇ refl _ | false. ⤇ refl _ ]

def bool_is_set : IsSet Bool
  ≔ is_set_from_codes Bool BoolCode bool_code_prop bool_encode bool_decode
      bool_decode_encode

def band_fst (a b : Bool) (h : Id Bool (band a b) true.) : Id Bool a true.
  ≔ match a [ true. ↦ true. | false. ↦ h ]

def band_snd (a b : Bool) (h : Id Bool (band a b) true.) : Id Bool b true.
  ≔ match a [
| true. ↦ h
| false. ↦ absurd (Id Bool b true.) (no_false_eq_true h)]

{` A boolean and its negation are not both true. `}
def not_and_bnot (b : Bool) (h : Id Bool b true.)
  (k : Id Bool (bnot b) true.)
  : Empty
  ≔ match b [ true. ↦ no_false_eq_true k | false. ↦ no_false_eq_true h ]

{` Negation is an involution (bnot_bnot), so it cancels from both sides
of an identification (bnot_cancel), and it fixes no boolean
(no_bnot_eq_self). The equality test beq a b is true exactly when a and
b are identified (id_from_beq, beq_from_id). `}
def bnot_bnot (b : Bool) : Id Bool (bnot (bnot b)) b ≔ match b [
| true. ↦ true.
| false. ↦ false.]

def bnot_cancel (a b : Bool) (e : Id Bool (bnot a) (bnot b)) : Id Bool a b
  ≔ match a, b [
| true., true. ↦ true.
| true., false. ↦ absurd (Id Bool true. false.) (no_false_eq_true e)
| false., true. ↦ absurd (Id Bool false. true.) (no_true_eq_false e)
| false., false. ↦ false.]

def no_bnot_eq_self (b : Bool) (e : Id Bool (bnot b) b) : Empty ≔ match b [
| true. ↦ no_false_eq_true e
| false. ↦ no_true_eq_false e]

def beq (a b : Bool) : Bool ≔ match a [ true. ↦ b | false. ↦ bnot b ]

def id_from_beq (a b : Bool) (h : IsTrue (beq a b)) : Id Bool a b
  ≔ match a, b [
| true., true. ↦ true.
| true., false. ↦ match h [ ]
| false., true. ↦ match h [ ]
| false., false. ↦ false.]

def beq_from_id (a b : Bool) (e : Id Bool a b) : IsTrue (beq a b)
  ≔ match e [ true. ⤇ () | false. ⤇ () ]

{` Laws of exclusive or and conjunction. `}
def bxor_false_right (a : Bool) : Id Bool (bxor a false.) a ≔ match a [
| true. ↦ true.
| false. ↦ false.]

def band_false_right (a : Bool) : Id Bool (band a false.) false.
  ≔ match a [ true. ↦ false. | false. ↦ false. ]

def bxor_comm (a b : Bool) : Id Bool (bxor a b) (bxor b a) ≔ match a, b [
| true., true. ↦ false.
| true., false. ↦ true.
| false., true. ↦ true.
| false., false. ↦ false.]

def bxor_bnot_right (a b : Bool)
  : Id Bool (bxor a (bnot b)) (bnot (bxor a b))
  ≔ match a [ true. ↦ refl (bnot (bnot b)) | false. ↦ refl (bnot b) ]

def bxor_bnot_bnot (a b : Bool)
  : Id Bool (bxor (bnot a) (bnot b)) (bxor a b)
  ≔ match a, b [
| true., true. ↦ false.
| true., false. ↦ true.
| false., true. ↦ true.
| false., false. ↦ false.]

def bxor_band_self (a b : Bool)
  : Id Bool (bxor (band a b) a) (band a (bnot b))
  ≔ match a, b [
| true., true. ↦ false.
| true., false. ↦ true.
| false., true. ↦ false.
| false., false. ↦ false.]

def bxor_interchange (a b c d : Bool)
  : Id Bool (bxor (bxor a b) (bxor c d)) (bxor (bxor a c) (bxor b d))
  ≔ match a, b, c, d [
| true., true., true., true. ↦ false.
| true., true., true., false. ↦ true.
| true., true., false., true. ↦ true.
| true., true., false., false. ↦ false.
| true., false., true., true. ↦ true.
| true., false., true., false. ↦ false.
| true., false., false., true. ↦ false.
| true., false., false., false. ↦ true.
| false., true., true., true. ↦ true.
| false., true., true., false. ↦ false.
| false., true., false., true. ↦ false.
| false., true., false., false. ↦ true.
| false., false., true., true. ↦ false.
| false., false., true., false. ↦ true.
| false., false., false., true. ↦ true.
| false., false., false., false. ↦ false.]

{` The parity of a product of differences: if z = a − b and w = c − d,
then z w = (a c + b d) − (a d + b c). `}
def bxor_band_expand (a b c d : Bool)
  : Id Bool
      (bxor (bxor (band a c) (band b d)) (bxor (band a d) (band b c)))
      (band (bxor a b) (bxor c d))
  ≔ match a, b, c, d [
| true., true., true., true. ↦ false.
| true., true., true., false. ↦ false.
| true., true., false., true. ↦ false.
| true., true., false., false. ↦ false.
| true., false., true., true. ↦ false.
| true., false., true., false. ↦ true.
| true., false., false., true. ↦ true.
| true., false., false., false. ↦ false.
| false., true., true., true. ↦ false.
| false., true., true., false. ↦ true.
| false., true., false., true. ↦ true.
| false., true., false., false. ↦ false.
| false., false., true., true. ↦ false.
| false., false., true., false. ↦ false.
| false., false., false., true. ↦ false.
| false., false., false., false. ↦ false.]
