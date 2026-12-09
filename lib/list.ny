{` Lists: concatenation and its laws, heads, tails and prefixes,
substitutions, and reversal. A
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

{` Appending one entry at the end. A list that ends in an entry is not
empty, and two such lists are equal exactly when their fronts and their
last entries are. Every non-empty list ends in an entry. `}
def snoc (A : Type) (u : List A) (x : A) : List A
  ≔ append A u (cons. x nil.)

def length_snoc (A : Type) (u : List A) (x : A)
  : Id Nat (length A (snoc A u x)) (suc. (length A u))
  ≔ match u [ nil. ↦ suc. zero. | cons. _ u ↦ suc. (length_snoc A u x) ]

def IsNil (A : Type) (u : List A) : Type ≔ match u [
| nil. ↦ Unit
| cons. _ _ ↦ Empty]

def no_nil_eq_cons (A : Type) (x : A) (u : List A)
  (p : Id (List A) nil. (cons. x u))
  : Empty
  ≔ tr (List A) (IsNil A) nil. (cons. x u) p ()

def no_nil_eq_snoc (A : Type) (u : List A) (x : A)
  (p : Id (List A) nil. (snoc A u x))
  : Empty
  ≔ match u [
| nil. ↦ no_nil_eq_cons A x nil. p
| cons. y u ↦ no_nil_eq_cons A y (snoc A u x) p]

def snoc_injective (A : Type) (u v : List A) (x y : A)
  (p : Id (List A) (snoc A u x) (snoc A v y))
  : Prod (Id (List A) u v) (Id A x y)
  ≔ match u, v [
| nil., nil. ↦ (nil., ap (list_head A x) p)
| nil., cons. b v ↦
    absurd (Prod (Id (List A) nil. (cons. b v)) (Id A x y))
      (no_nil_eq_snoc A v y (ap (list_tail A) p))
| cons. a u, nil. ↦
    absurd (Prod (Id (List A) (cons. a u) nil.) (Id A x y))
      (no_nil_eq_snoc A u x
         (inv (List A) (snoc A u x) nil. (ap (list_tail A) p)))
| cons. a u, cons. b v ↦
    let r ≔ snoc_injective A u v x y (ap (list_tail A) p) in
    (cons. (ap (list_head A a) p) (r .fst), r .snd)]

def SnocView (A : Type) (x : A) (u : List A) : Type ≔ sig (
  front : List A,
  last : A,
  whole : Id (List A) (cons. x u) (snoc A front last),
  len : Id Nat (length A front) (length A u) )

def snoc_view (A : Type) (x : A) (u : List A) : SnocView A x u ≔ match u [
| nil. ↦ (front ≔ nil., last ≔ x, whole ≔ cons. (refl x) nil., len ≔ zero.)
| cons. y u ↦
    let r ≔ snoc_view A y u in
    (front ≔ cons. x (r .front),
     last ≔ r .last,
     whole ≔ cons. (refl x) (r .whole),
     len ≔ suc. (r .len))]

{` Equality of lists is decidable when equality of entries is. `}
def list_dec (A : Type) (dec : (x y : A) → Sum (Id A x y) (Not (Id A x y)))
  (u v : List A)
  : Sum (Id (List A) u v) (Not (Id (List A) u v))
  ≔ match u, v [
| nil., nil. ↦ inl. nil.
| nil., cons. y v ↦ inr. (p ↦ no_nil_eq_cons A y v p)
| cons. x u, nil. ↦
    inr. (p ↦ no_nil_eq_cons A x u (inv (List A) (cons. x u) nil. p))
| cons. x u, cons. y v ↦ match dec x y [
  | inl. e ↦ match list_dec A dec u v [
    | inl. f ↦ inl. (cons. e f)
    | inr. n ↦ inr. (p ↦ n (ap (list_tail A) p))]
  | inr. n ↦ inr. (p ↦ n (ap (list_head A x) p))]]

{` Maps, membership, and lists without repetition. `}
def list_map (A B : Type) (f : A → B) (u : List A) : List B ≔ match u [
| nil. ↦ nil.
| cons. x u ↦ cons. (f x) (list_map A B f u)]

def length_map (A B : Type) (f : A → B) (u : List A)
  : Id Nat (length B (list_map A B f u)) (length A u)
  ≔ match u [ nil. ↦ zero. | cons. _ u ↦ suc. (length_map A B f u) ]

def map_map (A B C : Type) (f : A → B) (g : B → C) (u : List A)
  : Id (List C) (list_map B C g (list_map A B f u))
      (list_map A C (x ↦ g (f x)) u)
  ≔ match u [
| nil. ↦ nil.
| cons. x u ↦ cons. (refl (g (f x))) (map_map A B C f g u)]

{` The list of k copies of x. `}
def list_replicate (A : Type) (k : Nat) (x : A) : List A ≔ match k [
| zero. ↦ nil.
| suc. k ↦ cons. x (list_replicate A k x)]

def Elem (A : Type) (x : A) (u : List A) : Type ≔ match u [
| nil. ↦ Empty
| cons. y u ↦ Sum (Id A x y) (Elem A x u)]

def NoDup (A : Type) (u : List A) : Type ≔ match u [
| nil. ↦ Unit
| cons. x u ↦ Prod (Not (Elem A x u)) (NoDup A u)]

{` If g identifies no more entries than f does, membership and the absence
of repetition pass from the image under f to the image under g. `}
def elem_map_reflect (A B C : Type) (f : A → B) (g : A → C)
  (inj : (a a' : A) → Id C (g a) (g a') → Id B (f a) (f a')) (a : A)
  (u : List A) (m : Elem C (g a) (list_map A C g u))
  : Elem B (f a) (list_map A B f u)
  ≔ match u [
| nil. ↦ m
| cons. b u ↦ match m [
  | inl. p ↦ inl. (inj a b p)
  | inr. m ↦ inr. (elem_map_reflect A B C f g inj a u m)]]

def nodup_map_reflect (A B C : Type) (f : A → B) (g : A → C)
  (inj : (a a' : A) → Id C (g a) (g a') → Id B (f a) (f a')) (u : List A)
  (h : NoDup B (list_map A B f u))
  : NoDup C (list_map A C g u)
  ≔ match u [
| nil. ↦ ()
| cons. a u ↦ (
    m ↦ h .fst (elem_map_reflect A B C f g inj a u m),
    nodup_map_reflect A B C f g inj u (h .snd))]

{` Reversal. It turns concatenation around, so it reverses the order of
the two parts and reverses each (reverse_append), and it undoes itself
(reverse_reverse). `}
def reverse (A : Type) (u : List A) : List A ≔ match u [
| nil. ↦ nil.
| cons. x u ↦ snoc A (reverse A u) x]

def snoc_append (A : Type) (u v : List A) (x : A)
  : Id (List A) (snoc A (append A u v) x) (append A u (snoc A v x))
  ≔ append_assoc A u v (cons. x nil.)

def reverse_append (A : Type) (u v : List A)
  : Id (List A) (reverse A (append A u v))
      (append A (reverse A v) (reverse A u))
  ≔ match u [
| nil. ↦
    inv (List A) (append A (reverse A v) nil.) (reverse A v)
      (append_nil_right A (reverse A v))
| cons. x u ↦
    cat (List A) (snoc A (reverse A (append A u v)) x)
      (snoc A (append A (reverse A v) (reverse A u)) x)
      (append A (reverse A v) (snoc A (reverse A u) x))
      (ap (y ↦ snoc A y x) (reverse_append A u v))
      (snoc_append A (reverse A v) (reverse A u) x)]

def reverse_snoc (A : Type) (u : List A) (x : A)
  : Id (List A) (reverse A (snoc A u x)) (cons. x (reverse A u))
  ≔ reverse_append A u (cons. x nil.)

def reverse_reverse (A : Type) (u : List A)
  : Id (List A) (reverse A (reverse A u)) u
  ≔ match u [
| nil. ↦ nil.
| cons. x u ↦
    cat (List A) (reverse A (snoc A (reverse A u) x))
      (cons. x (reverse A (reverse A u))) (cons. x u)
      (reverse_snoc A (reverse A u) x)
      (cons. (refl x) (reverse_reverse A u))]
