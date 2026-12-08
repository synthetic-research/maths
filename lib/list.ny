{` Lists: concatenation and its laws, heads, tails and prefixes, and
substitutions. A
substitution sends each letter to a word; extended letter by letter it
becomes a map of words that preserves concatenation, that is, a
homomorphism of free monoids. `}

import "prelude"
import "id"
import "nat"

def append (A : Type) (u v : List A) : List A ≔ match u [
| nil. ↦ v
| cons. x u ↦ cons. x (append A u v)]

def append_nil_right (A : Type) (u : List A)
  : Id (List A) (append A u nil.) u
  ≔ match u [
| nil. ↦ nil.
| cons. x u ↦ cons. (refl x) (append_nil_right A u)]

def append_assoc (A : Type) (u v w : List A)
  : Id (List A) (append A (append A u v) w) (append A u (append A v w))
  ≔ match u [
| nil. ↦ refl (append A v w)
| cons. x u ↦ cons. (refl x) (append_assoc A u v w)]

def length_append (A : Type) (u v : List A)
  : Id Nat (length A (append A u v)) (nat_add (length A u) (length A v))
  ≔ match u [
| nil. ↦
    inv Nat (nat_add zero. (length A v)) (length A v)
      (nat_add_zero_left (length A v))
| cons. _ u ↦
    cat Nat (suc. (length A (append A u v)))
      (suc. (nat_add (length A u) (length A v)))
      (nat_add (suc. (length A u)) (length A v))
      (suc. (length_append A u v))
      (inv Nat (nat_add (suc. (length A u)) (length A v))
         (suc. (nat_add (length A u) (length A v)))
         (nat_add_suc_left (length A u) (length A v)))]

{` u is a prefix of v when v is u followed by some word. `}
def IsPrefix (A : Type) (u v : List A) : Type
  ≔ Pair (List A) (w ↦ Id (List A) (append A u w) v)

def prefix_trans (A : Type) (u v w : List A) (p : IsPrefix A u v)
  (q : IsPrefix A v w)
  : IsPrefix A u w
  ≔ (
  append A (p .fst) (q .fst),
  calc
    append A u (append A (p .fst) (q .fst))
    = append A (append A u (p .fst)) (q .fst)
        by ← append_assoc A u (p .fst) (q .fst)
    = append A v (q .fst)
        by ap (x ↦ append A x (q .fst)) (p .snd)
    = w
        by q .snd ∎)

{` The head of a list, with a default, and its tail. Applied to
identifications with ap, they give the injectivity of cons. `}
def list_head (A : Type) (d : A) (u : List A) : A ≔ match u [
| nil. ↦ d
| cons. x _ ↦ x]

def list_tail (A : Type) (u : List A) : List A ≔ match u [
| nil. ↦ nil.
| cons. _ v ↦ v]

{` The first k entries of a list. `}
def list_take (A : Type) (k : Nat) (u : List A) : List A ≔ match k [
| zero. ↦ nil.
| suc. k ↦ match u [ nil. ↦ nil. | cons. x v ↦ cons. x (list_take A k v) ]]

{` The substitution determined by a map from letters to words. `}
def substitute (A B : Type) (s : A → List B) (u : List A) : List B
  ≔ match u [
| nil. ↦ nil.
| cons. x u ↦ append B (s x) (substitute A B s u)]

def substitute_append (A B : Type) (s : A → List B) (u v : List A)
  : Id (List B) (substitute A B s (append A u v))
      (append B (substitute A B s u) (substitute A B s v))
  ≔ match u [
| nil. ↦ refl (substitute A B s v)
| cons. x u ↦ calc
    append B (s x) (substitute A B s (append A u v))
    = append B (s x) (append B (substitute A B s u) (substitute A B s v))
        by ap (append B (s x)) (substitute_append A B s u v)
    = append B (append B (s x) (substitute A B s u)) (substitute A B s v)
        by ← append_assoc B (s x) (substitute A B s u) (substitute A B s v) ∎]
