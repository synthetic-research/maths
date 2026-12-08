{` Natural numbers. Addition recurses on its second argument, so
nat_add m (suc. n) is suc. (nat_add m n) by definition. `}

import "prelude"
import "id"
import "hlevel"

def Nat : Type ≔ data [ zero. | suc. (_ : Nat) ]

def nat_add (m n : Nat) : Nat ≔ match n [
| zero. ↦ m
| suc. n ↦ suc. (nat_add m n)]

def nat_pred (n : Nat) : Nat ≔ match n [ zero. ↦ zero. | suc. n ↦ n ]

{` Encode–decode: Id Nat m n is logically equivalent to NatCode m n,
which is computed by recursion and is empty when m and n differ. `}
def NatCode (m n : Nat) : Type ≔ match m, n [
| zero., zero. ↦ Unit
| zero., suc. _ ↦ Empty
| suc. _, zero. ↦ Empty
| suc. m, suc. n ↦ NatCode m n]

def nat_encode (m n : Nat) (p : Id Nat m n) : NatCode m n ≔ match p [
| zero. ⤇ ()
| suc. q ⤇ nat_encode q.0 q.1 q.2]

def nat_decode (m n : Nat) (u : NatCode m n) : Id Nat m n ≔ match m, n [
| zero., zero. ↦ refl zero.
| zero., suc. _ ↦ match u [ ]
| suc. _, zero. ↦ match u [ ]
| suc. m, suc. n ↦ suc. (nat_decode m n u)]

{` So Nat is a set: the codes are propositions, and decoding after
encoding is the identity, by matching on the identification itself. `}
def nat_code_prop (m n : Nat) : IsProp (NatCode m n) ≔ match m, n [
| zero., zero. ↦ c d ↦ refl ()
| zero., suc. _ ↦ c ↦ match c [ ]
| suc. _, zero. ↦ c ↦ match c [ ]
| suc. m, suc. n ↦ nat_code_prop m n]

def nat_decode_encode (m n : Nat) (p : Id Nat m n)
  : Id (Id Nat m n) (nat_decode m n (nat_encode m n p)) p
  ≔ match p [
| zero. ⤇ refl _
| suc. q ⤇ suc. (nat_decode_encode q.0 q.1 q.2)]

def nat_is_set : IsSet Nat
  ≔ is_set_from_codes Nat NatCode nat_code_prop nat_encode nat_decode
      nat_decode_encode

def no_suc_eq_zero (n : Nat) (p : Id Nat (suc. n) zero.) : Empty
  ≔ nat_encode (suc. n) zero. p

def no_zero_eq_suc (n : Nat) (p : Id Nat zero. (suc. n)) : Empty
  ≔ nat_encode zero. (suc. n) p

def suc_injective (m n : Nat) (p : Id Nat (suc. m) (suc. n)) : Id Nat m n
  ≔ ap nat_pred p

{` No number is its own successor. `}
def nat_neq_suc (n : Nat) (p : Id Nat n (suc. n)) : Empty ≔ match n [
| zero. ↦ no_zero_eq_suc zero. p
| suc. n ↦ nat_neq_suc n (suc_injective n (suc. n) p)]

def nat_add_zero_left (n : Nat) : Id Nat (nat_add zero. n) n ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦ suc. (nat_add_zero_left n)]

def nat_add_suc_left (m n : Nat)
  : Id Nat (nat_add (suc. m) n) (suc. (nat_add m n))
  ≔ match n [
| zero. ↦ refl (suc. m)
| suc. n ↦ suc. (nat_add_suc_left m n)]

def nat_add_comm (m n : Nat) : Id Nat (nat_add m n) (nat_add n m)
  ≔ match n [
| zero. ↦ inv Nat (nat_add zero. m) m (nat_add_zero_left m)
| suc. n ↦
    cat Nat (suc. (nat_add m n)) (suc. (nat_add n m)) (nat_add (suc. n) m)
      (suc. (nat_add_comm m n))
      (inv Nat (nat_add (suc. n) m) (suc. (nat_add n m))
         (nat_add_suc_left n m))]

def nat_add_assoc (l m n : Nat)
  : Id Nat (nat_add (nat_add l m) n) (nat_add l (nat_add m n))
  ≔ match n [
| zero. ↦ refl (nat_add l m)
| suc. n ↦ suc. (nat_add_assoc l m n)]

def nat_add_cancel_right (k m n : Nat)
  (p : Id Nat (nat_add m k) (nat_add n k))
  : Id Nat m n
  ≔ match k [
| zero. ↦ p
| suc. k ↦
    nat_add_cancel_right k m n
      (suc_injective (nat_add m k) (nat_add n k) p)]

def nat_add_cancel_left (k m n : Nat)
  (p : Id Nat (nat_add k m) (nat_add k n))
  : Id Nat m n
  ≔ nat_add_cancel_right k m n
      (calc
         nat_add m k
         = nat_add k m
             by nat_add_comm m k
         = nat_add k n
             by p
         = nat_add n k
             by nat_add_comm k n ∎)

{` Order: Le m n says that m is at most n. It is computed, so its proofs
are unique. `}
def Le (m n : Nat) : Type ≔ match m, n [
| zero., _ ↦ Unit
| suc. _, zero. ↦ Empty
| suc. m, suc. n ↦ Le m n]

def le_refl (n : Nat) : Le n n ≔ match n [
| zero. ↦ ()
| suc. n ↦ le_refl n]

def le_suc (n : Nat) : Le n (suc. n) ≔ match n [
| zero. ↦ ()
| suc. n ↦ le_suc n]

def le_trans (l m n : Nat) (p : Le l m) (q : Le m n) : Le l n
  ≔ match l, m, n [
| zero., _, _ ↦ ()
| suc. _, zero., _ ↦ match p [ ]
| suc. _, suc. _, zero. ↦ match q [ ]
| suc. l, suc. m, suc. n ↦ le_trans l m n p q]

def le_add_left (m n : Nat) : Le n (nat_add m n) ≔ match n [
| zero. ↦ ()
| suc. n ↦ le_add_left m n]

{` Le along an identification of its lower bound. `}
def le_from_id (m m' n : Nat) (p : Id Nat m m') (q : Le m n) : Le m' n
  ≔ tr Nat (k ↦ Le k n) m m' p q

def length (A : Type) (xs : List A) : Nat ≔ match xs [
| nil. ↦ zero.
| cons. _ xs ↦ suc. (length A xs)]
