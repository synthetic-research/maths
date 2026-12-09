{` Finite types and vectors. Fin n has n elements: Fin 0 is empty, and
Fin (n + 1) is Option (Fin n), whose element none. comes first. Fin is
defined by recursion on n rather than as an indexed datatype: Narya
matches on an indexed datatype only when its indices are variables, while
an element of Fin (n + 1) can always be matched as an option. A function
Fin n → A is a vector, and two vectors are identified exactly when they
agree at every index: Id of a function type is a type of functions on
identifications. `}

import "prelude"
import "id"
import "nat"
import "arith"
import "hlevel"

def Fin (n : Nat) : Type ≔ match n [
| zero. ↦ Empty
| suc. n ↦ Option (Fin n)]

{` Option is a disjoint union, and some. is injective. `}
def IsNone (A : Type) (o : Option A) : Type ≔ match o [
| none. ↦ Unit
| some. _ ↦ Empty]

def no_none_eq_some (A : Type) (x : A) (p : Id (Option A) none. (some. x))
  : Empty
  ≔ tr (Option A) (IsNone A) none. (some. x) p ()

def no_some_eq_none (A : Type) (x : A) (p : Id (Option A) (some. x) none.)
  : Empty
  ≔ no_none_eq_some A x (inv (Option A) (some. x) none. p)

def option_get (A : Type) (d : A) (o : Option A) : A ≔ match o [
| none. ↦ d
| some. x ↦ x]

def some_injective (A : Type) (x y : A)
  (p : Id (Option A) (some. x) (some. y))
  : Id A x y
  ≔ ap (option_get A x) p

{` Equality on Fin n is decidable. `}
def Dec (A : Type) : Type ≔ Sum A (Not A)

def dec_some (n : Nat) (i j : Fin n) (d : Dec (Id (Fin n) i j))
  : Dec (Id (Option (Fin n)) (some. i) (some. j))
  ≔ match d [
| inl. p ↦ inl. (some. p)
| inr. q ↦ inr. (p ↦ q (some_injective (Fin n) i j p))]

def fin_dec (n : Nat) (i j : Fin n) : Dec (Id (Fin n) i j) ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i, j [
  | none., none. ↦ inl. (refl _)
  | none., some. j ↦ inr. (p ↦ no_none_eq_some (Fin n) j p)
  | some. i, none. ↦ inr. (p ↦ no_some_eq_none (Fin n) i p)
  | some. i, some. j ↦ dec_some n i j (fin_dec n i j)]]

{` Equality of numbers is decidable. `}
def dec_suc (m n : Nat) (d : Dec (Id Nat m n))
  : Dec (Id Nat (suc. m) (suc. n))
  ≔ match d [
| inl. p ↦ inl. (suc. p)
| inr. q ↦ inr. (p ↦ q (suc_injective m n p))]

def nat_dec (m n : Nat) : Dec (Id Nat m n) ≔ match m, n [
| zero., zero. ↦ inl. (refl zero.)
| zero., suc. n ↦ inr. (p ↦ no_zero_eq_suc n p)
| suc. m, zero. ↦ inr. (p ↦ no_suc_eq_zero m p)
| suc. m, suc. n ↦ dec_suc m n (nat_dec m n)]

{` The first value if the decision is yes, the second if it is no. `}
def dec_elim (A B : Type) (d : Dec A) (x y : B) : B ≔ match d [
| inl. _ ↦ x
| inr. _ ↦ y]

{` Search: a decidable property of the elements of Fin n either holds at
some element or fails at every element. The search tries none. first. `}
def fin_search_step (n : Nat) (P : Fin (suc. n) → Type) (d : Dec (P none.))
  (s : Sum (Pair (Fin n) (j ↦ P (some. j)))
         ((j : Fin n) → Not (P (some. j))))
  : Sum (Pair (Fin (suc. n)) P) ((i : Fin (suc. n)) → Not (P i))
  ≔ match d [
| inl. h ↦ inl. (none., h)
| inr. q ↦ match s [
  | inl. f ↦ inl. (some. (f .fst), f .snd)
  | inr. g ↦ inr. (i ↦ match i [ none. ↦ q | some. j ↦ g j ])]]

def fin_search (n : Nat) (P : Fin n → Type) (d : (i : Fin n) → Dec (P i))
  : Sum (Pair (Fin n) P) ((i : Fin n) → Not (P i))
  ≔ match n [
| zero. ↦ inr. (i ↦ match i [ ])
| suc. n ↦
    fin_search_step n P (d none.)
      (fin_search n (j ↦ P (some. j)) (j ↦ d (some. j)))]

{` Search on the numbers. A decidable property either holds at a least
number below N or at no number below N (nat_least_below), so one that
holds at N holds at a least number (nat_least), and the least number is
unique (nat_least_unique). One that holds at 0 and fails at N stops
holding on the way: it holds at some k and fails at k + 1
(nat_crossing). `}
def le_lt_or_eq (j N : Nat) (h : Le j N) : Sum (Le (suc. j) N) (Id Nat j N)
  ≔ match j, N [
| zero., zero. ↦ inr. (refl zero.)
| zero., suc. _ ↦ inl. ()
| suc. _, zero. ↦ match h [ ]
| suc. j, suc. N ↦ match le_lt_or_eq j N h [
  | inl. l ↦ inl. l
  | inr. e ↦ inr. (suc. e)]]

def NatLeast (P : Nat → Type) (k : Nat) : Type
  ≔ Prod (P k) ((j : Nat) → Le (suc. j) k → Not (P j))

def NatLeastBelow (P : Nat → Type) (N : Nat) : Type
  ≔ Sum (Pair Nat (k ↦ Prod (Le (suc. k) N) (NatLeast P k)))
      ((j : Nat) → Le (suc. j) N → Not (P j))

def nat_least_step (P : Nat → Type) (N : Nat) (d : Dec (P N))
  (s : NatLeastBelow P N)
  : NatLeastBelow P (suc. N)
  ≔ match s [
| inl. w ↦
    inl.
      (w .fst,
       (le_trans (suc. (w .fst)) N (suc. N) (w .snd .fst) (le_suc N),
        w .snd .snd))
| inr. g ↦ match d [
  | inl. p ↦ inl. (N, (le_refl N, (p, g)))
  | inr. q ↦
      inr.
        (j l ↦
         match le_lt_or_eq j N l [
         | inl. l' ↦ g j l'
         | inr. e ↦ p ↦ q (tr Nat P j N e p)])]]

def nat_least_below (P : Nat → Type) (d : (k : Nat) → Dec (P k)) (N : Nat)
  : NatLeastBelow P N
  ≔ match N [
| zero. ↦ inr. (j l ↦ absurd (Not (P j)) l)
| suc. N ↦ nat_least_step P N (d N) (nat_least_below P d N)]

def nat_least (P : Nat → Type) (d : (k : Nat) → Dec (P k)) (N : Nat)
  (h : P N)
  : Pair Nat (NatLeast P)
  ≔ match nat_least_below P d (suc. N) [
| inl. w ↦ (w .fst, w .snd .snd)
| inr. g ↦ absurd (Pair Nat (NatLeast P)) (g N (le_refl N) h)]

def nat_least_unique (P : Nat → Type) (k k' : Nat) (h : NatLeast P k)
  (h' : NatLeast P k')
  : Id Nat k k'
  ≔ match le_dec (suc. k) k' [
| inl. l ↦ absurd (Id Nat k k') (h' .snd k l (h .fst))
| inr. nl ↦ match le_dec (suc. k') k [
  | inl. l' ↦ absurd (Id Nat k k') (h .snd k' l' (h' .fst))
  | inr. nl' ↦
      le_antisym k k' (lt_from_not_le (suc. k') k nl')
        (lt_from_not_le (suc. k) k' nl)]]

def nat_crossing (P : Nat → Type) (d : (k : Nat) → Dec (P k)) (N : Nat)
  (p0 : P zero.) (pN : Not (P N))
  : Pair Nat (k ↦ Prod (P k) (Not (P (suc. k))))
  ≔ match N [
| zero. ↦ absurd (Pair Nat (k ↦ Prod (P k) (Not (P (suc. k))))) (pN p0)
| suc. N ↦ match d N [
  | inl. p ↦ (N, (p, pN))
  | inr. q ↦ nat_crossing P d N p0 q]]

{` Equality of vectors of numbers is decidable: search for an index at
which they differ. A decidable proposition follows from its double
negation. `}
def dec_not (A : Type) (d : Dec A) : Dec (Not A) ≔ match d [
| inl. a ↦ inr. (f ↦ f a)
| inr. f ↦ inl. f]

def dec_not_not_elim (A : Type) (d : Dec A) (h : Not (Not A)) : A
  ≔ match d [ inl. a ↦ a | inr. f ↦ absurd A (h f) ]

def vec_dec_from_search (n : Nat) (c d : Fin n → Nat)
  (s : Sum (Pair (Fin n) (k ↦ Not (Id Nat (c k) (d k))))
         ((k : Fin n) → Not (Not (Id Nat (c k) (d k)))))
  : Dec (Id (Fin n → Nat) c d)
  ≔ match s [
| inl. f ↦ inr. (p ↦ f .snd (happly (Fin n) Nat c d p (f .fst)))
| inr. g ↦
    inl.
      (funext (Fin n) Nat c d
         (k ↦
          dec_not_not_elim (Id Nat (c k) (d k)) (nat_dec (c k) (d k)) (g k)))]

def vec_dec (n : Nat) (c d : Fin n → Nat) : Dec (Id (Fin n → Nat) c d)
  ≔ vec_dec_from_search n c d
      (fin_search n (k ↦ Not (Id Nat (c k) (d k)))
         (k ↦ dec_not (Id Nat (c k) (d k)) (nat_dec (c k) (d k))))

{` Injective, surjective and bijective maps, and a decision of
injectivity for maps between finite types: search for two different
elements with the same image. These are the notions for sets. Surjective
gives a preimage of each element as data, rather than the propositional
truncation of one: it is split surjectivity. Injective asks that equal
images come from equal elements; between types that are not sets, an
embedding asks more. Injective is a proposition when A is a set
(injective_is_prop). An injective map into a set has at most one
preimage of each element (fibre_is_prop_from_injective), so for such a
map Surjective is a proposition too (surjective_is_prop), and Bijective
is one when A and B are sets (bijective_is_prop). `}
def Injective (A B : Type) (f : A → B) : Type
  ≔ (x y : A) → Id B (f x) (f y) → Id A x y

def Surjective (A B : Type) (f : A → B) : Type
  ≔ (y : B) → Pair A (x ↦ Id B (f x) y)

def Bijective (A B : Type) (f : A → B) : Type
  ≔ Prod (Injective A B f) (Surjective A B f)

def injective_is_prop (A B : Type) (sa : IsSet A) (f : A → B)
  : IsProp (Injective A B f)
  ≔ pi_is_prop A (x ↦ (y : A) → Id B (f x) (f y) → Id A x y)
      (x ↦
       pi_is_prop A (y ↦ Id B (f x) (f y) → Id A x y)
         (y ↦ pi_is_prop (Id B (f x) (f y)) (_ ↦ Id A x y) (_ ↦ sa x y)))

def fibre_is_prop_from_injective (A B : Type) (sb : IsSet B) (f : A → B)
  (i : Injective A B f) (y : B)
  : IsProp (Pair A (x ↦ Id B (f x) y))
  ≔ u v ↦
    pair_id_from_fst A (x ↦ Id B (f x) y) (x ↦ sb (f x) y) u v
      (i (u .fst) (v .fst)
         (cat B (f (u .fst)) y (f (v .fst)) (u .snd)
            (inv B (f (v .fst)) y (v .snd))))

def surjective_is_prop (A B : Type) (sb : IsSet B) (f : A → B)
  (i : Injective A B f)
  : IsProp (Surjective A B f)
  ≔ pi_is_prop B (y ↦ Pair A (x ↦ Id B (f x) y))
      (y ↦ fibre_is_prop_from_injective A B sb f i y)

def bijective_is_prop (A B : Type) (sa : IsSet A) (sb : IsSet B)
  (f : A → B)
  : IsProp (Bijective A B f)
  ≔ u v ↦ (
  injective_is_prop A B sa f (u .fst) (v .fst),
  surjective_is_prop A B sb f (u .fst) (u .snd) (v .snd))

def dec_prod (A B : Type) (a : Dec A) (b : Dec B) : Dec (Prod A B)
  ≔ match a [
| inl. x ↦ match b [
  | inl. y ↦ inl. (x, y)
  | inr. g ↦ inr. (p ↦ g (p .snd))]
| inr. f ↦ inr. (p ↦ f (p .fst))]

def dec_pair_from_search (n : Nat) (P : Fin n → Type)
  (s : Sum (Pair (Fin n) P) ((i : Fin n) → Not (P i)))
  : Dec (Pair (Fin n) P)
  ≔ match s [ inl. p ↦ inl. p | inr. g ↦ inr. (p ↦ g (p .fst) (p .snd)) ]

def Collision (n k : Nat) (f : Fin n → Fin k) (x : Fin n) : Type
  ≔ Pair (Fin n) (y ↦ Prod (Id (Fin k) (f x) (f y)) (Not (Id (Fin n) x y)))

def collision_dec (n k : Nat) (f : Fin n → Fin k) (x : Fin n)
  : Dec (Collision n k f x)
  ≔ dec_pair_from_search n
      (y ↦ Prod (Id (Fin k) (f x) (f y)) (Not (Id (Fin n) x y)))
      (fin_search n
         (y ↦ Prod (Id (Fin k) (f x) (f y)) (Not (Id (Fin n) x y)))
         (y ↦
          dec_prod (Id (Fin k) (f x) (f y)) (Not (Id (Fin n) x y))
            (fin_dec k (f x) (f y))
            (dec_not (Id (Fin n) x y) (fin_dec n x y))))

def injective_from_no_collision (n k : Nat) (f : Fin n → Fin k)
  (g : (x : Fin n) → Not (Collision n k f x))
  : Injective (Fin n) (Fin k) f
  ≔ x y e ↦ match fin_dec n x y [
| inl. p ↦ p
| inr. q ↦ match g x (y, (e, q)) [ ]]

def fin_injective_dec (n k : Nat) (f : Fin n → Fin k)
  : Dec (Injective (Fin n) (Fin k) f)
  ≔ match fin_search n (Collision n k f) (collision_dec n k f) [
| inl. c ↦
    inr.
      (h ↦ c .snd .snd .snd (h (c .fst) (c .snd .fst) (c .snd .snd .fst)))
| inr. g ↦ inl. (injective_from_no_collision n k f g)]

{` The first value if the boolean is true, the second if it is false. `}
def bool_case (A : Type) (b : Bool) (t f : A) : A ≔ match b [
| true. ↦ t
| false. ↦ f]

{` The sum of the entries of a vector. `}
def fin_sum (n : Nat) (f : Fin n → Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ nat_add (f none.) (fin_sum n (j ↦ f (some. j)))]

{` Replacing one entry of a vector, and the vector with a single
non-zero entry. `}
def update (A : Type) (n : Nat) (i : Fin n) (x : A) (c : Fin n → A)
  (k : Fin n)
  : A
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i, k [
  | none., none. ↦ x
  | none., some. k ↦ c (some. k)
  | some. _, none. ↦ c none.
  | some. i, some. k ↦ update A n i x (j ↦ c (some. j)) k]]

def update_at (A : Type) (n : Nat) (i : Fin n) (x : A) (c : Fin n → A)
  : Id A (update A n i x c i) x
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ refl x
  | some. i ↦ update_at A n i x (j ↦ c (some. j))]]

def update_away (A : Type) (n : Nat) (i k : Fin n) (x : A) (c : Fin n → A)
  (q : Not (Id (Fin n) i k))
  : Id A (update A n i x c k) (c k)
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i, k [
  | none., none. ↦ match q (refl _) [ ]
  | none., some. k ↦ refl _
  | some. _, none. ↦ refl _
  | some. i, some. k ↦
      update_away A n i k x (j ↦ c (some. j)) (p ↦ q (some. p))]]

def point (n : Nat) (i : Fin n) (x : Nat) (k : Fin n) : Nat
  ≔ update Nat n i x (_ ↦ zero.) k

{` Pointwise addition of vectors, a commutative monoid. Its laws hold at
every index, so they hold for vectors by function extensionality. `}
def vadd (n : Nat) (c d : Fin n → Nat) (k : Fin n) : Nat
  ≔ nat_add (c k) (d k)

def vzero (n : Nat) (k : Fin n) : Nat ≔ zero.

def vadd_zero_right (n : Nat) (c : Fin n → Nat)
  : Id (Fin n → Nat) (vadd n c (vzero n)) c
  ≔ funext (Fin n) Nat (vadd n c (vzero n)) c (k ↦ refl (c k))

def vadd_comm (n : Nat) (c d : Fin n → Nat)
  : Id (Fin n → Nat) (vadd n c d) (vadd n d c)
  ≔ funext (Fin n) Nat (vadd n c d) (vadd n d c)
      (k ↦ nat_add_comm (c k) (d k))

def vadd_assoc (n : Nat) (b c d : Fin n → Nat)
  : Id (Fin n → Nat) (vadd n (vadd n b c) d) (vadd n b (vadd n c d))
  ≔ funext (Fin n) Nat (vadd n (vadd n b c) d) (vadd n b (vadd n c d))
      (k ↦ nat_add_assoc (b k) (c k) (d k))

def vadd_right_comm (n : Nat) (b c d : Fin n → Nat)
  : Id (Fin n → Nat) (vadd n (vadd n b c) d) (vadd n (vadd n b d) c)
  ≔ funext (Fin n) Nat (vadd n (vadd n b c) d) (vadd n (vadd n b d) c)
      (k ↦ nat_add_right_comm (b k) (c k) (d k))

def vadd_interchange (n : Nat) (a b c d : Fin n → Nat)
  : Id (Fin n → Nat) (vadd n (vadd n a b) (vadd n c d))
      (vadd n (vadd n a c) (vadd n b d))
  ≔ funext (Fin n) Nat (vadd n (vadd n a b) (vadd n c d))
      (vadd n (vadd n a c) (vadd n b d))
      (k ↦ nat_add_interchange (a k) (b k) (c k) (d k))

def vadd_cancel_right (n : Nat) (b c d : Fin n → Nat)
  (p : Id (Fin n → Nat) (vadd n b d) (vadd n c d))
  : Id (Fin n → Nat) b c
  ≔ funext (Fin n) Nat b c
      (k ↦
       nat_add_cancel_right (d k) (b k) (c k)
         (happly (Fin n) Nat (vadd n b d) (vadd n c d) p k))

def vadd_zero_left (n : Nat) (c : Fin n → Nat)
  : Id (Fin n → Nat) (vadd n (vzero n) c) c
  ≔ funext (Fin n) Nat (vadd n (vzero n) c) c (k ↦ nat_add_zero_left (c k))

{` Pointwise truncated subtraction: when d is at most c at every index,
(c - d) + d = c. `}
def vsub (n : Nat) (c d : Fin n → Nat) (k : Fin n) : Nat
  ≔ nat_sub (c k) (d k)

def vsub_add_from_le (n : Nat) (c d : Fin n → Nat)
  (h : (k : Fin n) → Le (d k) (c k))
  : Id (Fin n → Nat) (vadd n (vsub n c d) d) c
  ≔ funext (Fin n) Nat (vadd n (vsub n c d) d) c
      (k ↦ sub_add_from_le (c k) (d k) (h k))

{` Replacing the entry at i by r and adding x at i gives back c when
r + x is the old entry. `}
def update_add_point (n : Nat) (i : Fin n) (r x : Nat) (c : Fin n → Nat)
  (h : Id Nat (nat_add r x) (c i)) (k : Fin n)
  : Id Nat (nat_add (update Nat n i r c k) (point n i x k)) (c k)
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i, k [
  | none., none. ↦ h
  | none., some. _ ↦ refl _
  | some. _, none. ↦ refl _
  | some. i, some. k ↦ update_add_point n i r x (j ↦ c (some. j)) h k]]

{` Sums of vectors. `}
def fin_sum_ext (n : Nat) (f g : Fin n → Nat)
  (h : (k : Fin n) → Id Nat (f k) (g k))
  : Id Nat (fin_sum n f) (fin_sum n g)
  ≔ ap (fin_sum n) (funext (Fin n) Nat f g h)

def fin_sum_zero (n : Nat) : Id Nat (fin_sum n (vzero n)) zero. ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦
    cat Nat (nat_add zero. (fin_sum n (vzero n))) (nat_add zero. zero.)
      zero. (ap (nat_add zero.) (fin_sum_zero n)) (refl zero.)]

def fin_sum_point (n : Nat) (i : Fin n) (x : Nat)
  : Id Nat (fin_sum n (point n i x)) x
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ ap (nat_add x) (fin_sum_zero n)
  | some. i ↦
      cat Nat (nat_add zero. (fin_sum n (point n i x))) (nat_add zero. x) x
        (ap (nat_add zero.) (fin_sum_point n i x)) (nat_add_zero_left x)]]

def fin_sum_add (n : Nat) (f g : Fin n → Nat)
  : Id Nat (fin_sum n (vadd n f g)) (nat_add (fin_sum n f) (fin_sum n g))
  ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦ calc
    nat_add (nat_add (f none.) (g none.))
      (fin_sum n (vadd n (j ↦ f (some. j)) (j ↦ g (some. j))))
    = nat_add (nat_add (f none.) (g none.))
        (nat_add (fin_sum n (j ↦ f (some. j)))
           (fin_sum n (j ↦ g (some. j))))
        by ap (nat_add (nat_add (f none.) (g none.)))
             (fin_sum_add n (j ↦ f (some. j)) (j ↦ g (some. j)))
    = nat_add (nat_add (f none.) (fin_sum n (j ↦ f (some. j))))
        (nat_add (g none.) (fin_sum n (j ↦ g (some. j))))
        by nat_add_interchange (f none.) (g none.)
             (fin_sum n (j ↦ f (some. j))) (fin_sum n (j ↦ g (some. j))) ∎]

{` Weighting by a vector with a single entry 1 at i picks out the entry at
i. `}
def fin_sum_point_mul (n : Nat) (i : Fin n) (f : Fin n → Nat)
  : Id Nat (fin_sum n (j ↦ nat_mul (point n i 1 j) (f j))) (f i)
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ calc
      nat_add (nat_mul 1 (f none.))
        (fin_sum n (j ↦ nat_mul zero. (f (some. j))))
      = nat_add (f none.) (fin_sum n (j ↦ nat_mul zero. (f (some. j))))
          by ap
               (x ↦ nat_add x (fin_sum n (j ↦ nat_mul zero. (f (some. j)))))
               (nat_mul_one_left (f none.))
      = nat_add (f none.) (fin_sum n (vzero n))
          by ap (nat_add (f none.))
               (fin_sum_ext n (j ↦ nat_mul zero. (f (some. j))) (vzero n)
                  (j ↦ nat_mul_zero_left (f (some. j))))
      = f none.
          by ap (nat_add (f none.)) (fin_sum_zero n) ∎
  | some. i ↦ calc
      nat_add (nat_mul zero. (f none.))
        (fin_sum n (j ↦ nat_mul (point n i 1 j) (f (some. j))))
      = nat_add zero.
          (fin_sum n (j ↦ nat_mul (point n i 1 j) (f (some. j))))
          by ap
               (x ↦
                nat_add x
                  (fin_sum n (j ↦ nat_mul (point n i 1 j) (f (some. j)))))
               (nat_mul_zero_left (f none.))
      = nat_add zero. (f (some. i))
          by ap (nat_add zero.) (fin_sum_point_mul n i (j ↦ f (some. j)))
      = f (some. i)
          by nat_add_zero_left (f (some. i)) ∎]]

def point_mul (n : Nat) (i : Fin n) (f : Fin n → Nat) (k : Fin n)
  : Id Nat (nat_mul (point n i 1 k) (f k)) (point n i (f i) k)
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i, k [
  | none., none. ↦ nat_mul_one_left (f none.)
  | none., some. k ↦ nat_mul_zero_left (f (some. k))
  | some. _, none. ↦ nat_mul_zero_left (f none.)
  | some. i, some. k ↦ point_mul n i (j ↦ f (some. j)) k]]

{` Order and sums: an entry is at most the sum, sums are monotone, and an
entry of point n i x is at most the entry at i of any vector that is at
least x somewhere. `}
def le_fin_sum (n : Nat) (f : Fin n → Nat) (k : Fin n)
  : Le (f k) (fin_sum n f)
  ≔ match n [
| zero. ↦ match k [ ]
| suc. n ↦ match k [
  | none. ↦
      le_add_right (f none.) (f none.) (fin_sum n (j ↦ f (some. j)))
        (le_refl (f none.))
  | some. k ↦
      le_trans (f (some. k)) (fin_sum n (j ↦ f (some. j)))
        (nat_add (f none.) (fin_sum n (j ↦ f (some. j))))
        (le_fin_sum n (j ↦ f (some. j)) k)
        (le_add_left (f none.) (fin_sum n (j ↦ f (some. j))))]]

def fin_sum_le (n : Nat) (f g : Fin n → Nat)
  (h : (k : Fin n) → Le (f k) (g k))
  : Le (fin_sum n f) (fin_sum n g)
  ≔ match n [
| zero. ↦ ()
| suc. n ↦
    add_le_add (f none.) (g none.) (fin_sum n (j ↦ f (some. j)))
      (fin_sum n (j ↦ g (some. j))) (h none.)
      (fin_sum_le n (j ↦ f (some. j)) (j ↦ g (some. j)) (j ↦ h (some. j)))]

def point_le (n : Nat) (i k : Fin n) (x : Nat) (f : Fin n → Nat)
  (h : Le x (f k))
  : Le (point n i x k) (f i)
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i, k [
  | none., none. ↦ h
  | none., some. _ ↦ ()
  | some. _, none. ↦ ()
  | some. i, some. k ↦ point_le n i k x (j ↦ f (some. j)) h]]

{` Every vector of numbers on Fin (n + 1) has an entry that no entry
exceeds (fin_argmax). argmax_step compares the first entry with the
largest of the others. `}
def argmax_step (n : Nat) (f : Fin (suc. (suc. n)) → Nat)
  (i : Fin (suc. n))
  (hi : (j : Fin (suc. n)) → Le (f (some. j)) (f (some. i)))
  (d : Sum (Le (f none.) (f (some. i))) (Not (Le (f none.) (f (some. i)))))
  : Pair (Fin (suc. (suc. n)))
      (k ↦ (j : Fin (suc. (suc. n))) → Le (f j) (f k))
  ≔ match d [
| inl. le ↦ (some. i, j ↦ match j [ none. ↦ le | some. j ↦ hi j ])
| inr. nle ↦ (
    none.,
    j ↦ match j [
    | none. ↦ le_refl (f none.)
    | some. j ↦
        le_trans (f (some. j)) (f (some. i)) (f none.) (hi j)
          (le_trans (f (some. i)) (suc. (f (some. i))) (f none.)
             (le_suc (f (some. i)))
             (lt_from_not_le (f none.) (f (some. i)) nle))])]

def fin_argmax (n : Nat) (f : Fin (suc. n) → Nat)
  : Pair (Fin (suc. n)) (i ↦ (j : Fin (suc. n)) → Le (f j) (f i))
  ≔ match n [
| zero. ↦ (
    none.,
    j ↦ match j [ none. ↦ le_refl (f none.) | some. e ↦ match e [ ] ])
| suc. n ↦
    let w ≔ fin_argmax n (j ↦ f (some. j)) in
    argmax_step n f (w .fst) (w .snd)
      (le_dec (f none.) (f (some. (w .fst))))]

{` The value of an element as a natural number, which is below n, and the
last element of Fin (suc. m), whose value is m. `}
def fin_val (n : Nat) (i : Fin n) : Nat ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [ none. ↦ zero. | some. j ↦ suc. (fin_val n j) ]]

def fin_val_le (m : Nat) (j : Fin (suc. m)) : Le (fin_val (suc. m) j) m
  ≔ match m [
| zero. ↦ match j [ none. ↦ () | some. e ↦ match e [ ] ]
| suc. m ↦ match j [ none. ↦ () | some. j ↦ fin_val_le m j ]]

def fin_last (m : Nat) : Fin (suc. m) ≔ match m [
| zero. ↦ none.
| suc. m ↦ some. (fin_last m)]

def fin_is_last (m : Nat) (i : Fin (suc. m)) : Bool ≔ match m [
| zero. ↦ true.
| suc. m ↦ match i [ none. ↦ false. | some. j ↦ fin_is_last m j ]]

def fin_is_last_last (m : Nat) : Id Bool (fin_is_last m (fin_last m)) true.
  ≔ match m [ zero. ↦ refl true. | suc. m ↦ fin_is_last_last m ]

def fin_val_last (m : Nat) : Id Nat (fin_val (suc. m) (fin_last m)) m
  ≔ match m [ zero. ↦ refl zero. | suc. m ↦ suc. (fin_val_last m) ]

{` Elements are determined by their values (fin_val_injective), which are
below n (fin_val_lt), and each number below n is the value of an element
(fin_of_lt, fin_val_of_lt). Elements are ordered by their values: a
decidable property either holds at a least element or at none
(fin_least), searching from none. as fin_search does. `}
def fin_val_injective (n : Nat) (i j : Fin n)
  (e : Id Nat (fin_val n i) (fin_val n j))
  : Id (Fin n) i j
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ match j [
    | none. ↦ refl (none. : Fin (suc. n))
    | some. j ↦
        absurd (Id (Fin (suc. n)) none. (some. j))
          (no_zero_eq_suc (fin_val n j) e)]
  | some. i ↦ match j [
    | none. ↦
        absurd (Id (Fin (suc. n)) (some. i) none.)
          (no_suc_eq_zero (fin_val n i) e)
    | some. j ↦
        some.
          (fin_val_injective n i j
             (suc_injective (fin_val n i) (fin_val n j) e))]]]

def fin_val_lt (n : Nat) (i : Fin n) : Le (suc. (fin_val n i)) n
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [ none. ↦ () | some. i ↦ fin_val_lt n i ]]

def fin_of_lt (n k : Nat) (h : Le (suc. k) n) : Fin n ≔ match n [
| zero. ↦ match h [ ]
| suc. n ↦ match k [ zero. ↦ none. | suc. k ↦ some. (fin_of_lt n k h) ]]

def fin_val_of_lt (n k : Nat) (h : Le (suc. k) n)
  : Id Nat (fin_val n (fin_of_lt n k h)) k
  ≔ match n [
| zero. ↦ match h [ ]
| suc. n ↦ match k [
  | zero. ↦ refl zero.
  | suc. k ↦ suc. (fin_val_of_lt n k h)]]

def FinLeast (n : Nat) (P : Fin n → Type) (i : Fin n) : Type
  ≔ Prod (P i)
      ((j : Fin n) → Le (suc. (fin_val n j)) (fin_val n i) → Not (P j))

def fin_least_some (n : Nat) (P : Fin (suc. n) → Type) (q : Not (P none.))
  (i : Fin n)
  (h : (j : Fin n) → Le (suc. (fin_val n j)) (fin_val n i)
       → Not (P (some. j))) (j : Fin (suc. n))
  (l : Le (suc. (fin_val (suc. n) j)) (fin_val (suc. n) (some. i)))
  : Not (P j)
  ≔ match j [ none. ↦ q | some. j ↦ h j l ]

def fin_least_some_none (n : Nat) (P : Fin (suc. n) → Type)
  (q : Not (P none.)) (g : (j : Fin n) → Not (P (some. j)))
  (i : Fin (suc. n))
  : Not (P i)
  ≔ match i [ none. ↦ q | some. j ↦ g j ]

def fin_least_step (n : Nat) (P : Fin (suc. n) → Type) (d : Dec (P none.))
  (s : Sum (Pair (Fin n) (FinLeast n (j ↦ P (some. j))))
         ((j : Fin n) → Not (P (some. j))))
  : Sum (Pair (Fin (suc. n)) (FinLeast (suc. n) P))
      ((i : Fin (suc. n)) → Not (P i))
  ≔ match d [
| inl. p ↦ inl. (none., (p, j l ↦ absurd (Not (P j)) l))
| inr. q ↦ match s [
  | inl. w ↦
      inl.
        (some. (w .fst),
         (w .snd .fst, fin_least_some n P q (w .fst) (w .snd .snd)))
  | inr. g ↦ inr. (i ↦ fin_least_some_none n P q g i)]]

def fin_least (n : Nat) (P : Fin n → Type) (d : (i : Fin n) → Dec (P i))
  : Sum (Pair (Fin n) (FinLeast n P)) ((i : Fin n) → Not (P i))
  ≔ match n [
| zero. ↦ inr. (i ↦ match i [ ])
| suc. n ↦
    fin_least_step n P (d none.)
      (fin_least n (j ↦ P (some. j)) (j ↦ d (some. j)))]

{` Sums over the numbers below K: nat_sum K g is g 0 + ⋯ + g (K - 1),
the sum over Fin K of g at the value of each element. Splitting off the
first term leaves the sum of g (e + 1), by definition, and splitting off
the last is nat_sum_snoc. These sums are additive, a constant sum is a
product, and a factor comes out of a sum. They grow with K
(nat_sum_mono), and not past H when the terms from H on are 0
(nat_sum_eq_from_zero). A term is at most the sum (le_nat_sum). A sum of
numbers at most 1, at most one of which is positive, is at most 1, a
positive sum has a positive term, and a sum
of Kronecker deltas picks out one term: the sum of δ(y, e) over e < h is
1 when y < h and 0 otherwise (nat_sum_delta_ind, and delta_sum_lt for
the terms δ(x, e + 1)). Telescoping: if g (t + 1) + h t = g t + k t for every t, then g K plus
the sum of h is g 0 plus the sum of k. `}
def nat_sum (K : Nat) (g : Nat → Nat) : Nat
  ≔ fin_sum K (j ↦ g (fin_val K j))

def nat_sum_snoc (K : Nat) (g : Nat → Nat)
  : Id Nat (nat_sum (suc. K) g) (nat_add (nat_sum K g) (g K))
  ≔ match K [
| zero. ↦
    inv Nat (nat_add zero. (g zero.)) (g zero.)
      (nat_add_zero_left (g zero.))
| suc. K ↦ calc
    nat_add (g zero.) (nat_sum (suc. K) (e ↦ g (suc. e)))
    = nat_add (g zero.) (nat_add (nat_sum K (e ↦ g (suc. e))) (g (suc. K)))
        by ap (nat_add (g zero.)) (nat_sum_snoc K (e ↦ g (suc. e)))
    = nat_add (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e)))) (g (suc. K))
        by ← nat_add_assoc (g zero.) (nat_sum K (e ↦ g (suc. e)))
               (g (suc. K)) ∎]

def nat_sum_ext (K : Nat) (g h : Nat → Nat)
  (p : (e : Nat) → Id Nat (g e) (h e))
  : Id Nat (nat_sum K g) (nat_sum K h)
  ≔ fin_sum_ext K (j ↦ g (fin_val K j)) (j ↦ h (fin_val K j))
      (j ↦ p (fin_val K j))

def nat_sum_add (K : Nat) (g h : Nat → Nat)
  : Id Nat (nat_sum K (e ↦ nat_add (g e) (h e)))
      (nat_add (nat_sum K g) (nat_sum K h))
  ≔ fin_sum_add K (j ↦ g (fin_val K j)) (j ↦ h (fin_val K j))

def nat_sum_zero_from (K : Nat) (g : Nat → Nat)
  (z : (e : Nat) → Id Nat (g e) zero.)
  : Id Nat (nat_sum K g) zero.
  ≔ cat Nat (nat_sum K g) (fin_sum K (vzero K)) zero.
      (nat_sum_ext K g (_ ↦ zero.) z) (fin_sum_zero K)

def nat_sum_mono (K L : Nat) (g : Nat → Nat) (h : Le K L)
  : Le (nat_sum K g) (nat_sum L g)
  ≔ match K, L [
| zero., _ ↦ ()
| suc. _, zero. ↦ match h [ ]
| suc. K, suc. L ↦
    add_le_add_left (nat_sum K (e ↦ g (suc. e)))
      (nat_sum L (e ↦ g (suc. e))) (g zero.)
      (nat_sum_mono K L (e ↦ g (suc. e)) h)]

def nat_sum_eq_from_zero (H W : Nat) (g : Nat → Nat) (hw : Le H W)
  (z : (e : Nat) → Le H e → Id Nat (g e) zero.)
  : Id Nat (nat_sum W g) (nat_sum H g)
  ≔ match H, W [
| zero., _ ↦ nat_sum_zero_from W g (e ↦ z e ())
| suc. _, zero. ↦ match hw [ ]
| suc. H, suc. W ↦
    ap (nat_add (g zero.))
      (nat_sum_eq_from_zero H W (e ↦ g (suc. e)) hw (e le ↦ z (suc. e) le))]

def nat_sum_const (K c : Nat) : Id Nat (nat_sum K (_ ↦ c)) (nat_mul c K)
  ≔ match K [
| zero. ↦ refl zero.
| suc. K ↦
    cat Nat (nat_add c (nat_sum K (_ ↦ c))) (nat_add c (nat_mul c K))
      (nat_add (nat_mul c K) c) (ap (nat_add c) (nat_sum_const K c))
      (nat_add_comm c (nat_mul c K))]

def nat_sum_mul_left (K x : Nat) (g : Nat → Nat)
  : Id Nat (nat_sum K (e ↦ nat_mul x (g e))) (nat_mul x (nat_sum K g))
  ≔ match K [
| zero. ↦ refl zero.
| suc. K ↦
    cat Nat
      (nat_add (nat_mul x (g zero.))
         (nat_sum K (e ↦ nat_mul x (g (suc. e)))))
      (nat_add (nat_mul x (g zero.))
         (nat_mul x (nat_sum K (e ↦ g (suc. e)))))
      (nat_mul x (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e)))))
      (ap (nat_add (nat_mul x (g zero.)))
         (nat_sum_mul_left K x (e ↦ g (suc. e))))
      (inv Nat (nat_mul x (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e)))))
         (nat_add (nat_mul x (g zero.))
            (nat_mul x (nat_sum K (e ↦ g (suc. e)))))
         (nat_mul_add_left x (g zero.) (nat_sum K (e ↦ g (suc. e)))))]

def le_nat_sum (K : Nat) (g : Nat → Nat) (d : Nat) (l : Le (suc. d) K)
  : Le (g d) (nat_sum K g)
  ≔ tr Nat (x ↦ Le (g x) (nat_sum K g)) (fin_val K (fin_of_lt K d l)) d
      (fin_val_of_lt K d l)
      (le_fin_sum K (j ↦ g (fin_val K j)) (fin_of_lt K d l))

def nat_sum_le_one (K : Nat) (g : Nat → Nat)
  (bound : (e : Nat) → Le (g e) 1)
  (uniq : (e e' : Nat) → Le 1 (g e) → Le 1 (g e') → Id Nat e e')
  : Le (nat_sum K g) 1
  ≔ match K [
| zero. ↦ ()
| suc. K ↦ match le_dec 1 (g zero.) [
  | inl. h ↦
      le_from_id (g zero.) (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e))))
        1
        (ap (nat_add (g zero.))
           (inv Nat (nat_sum K (e ↦ g (suc. e))) zero.
              (nat_sum_zero_from K (e ↦ g (suc. e))
                 (e ↦
                  zero_from_not_pos (g (suc. e))
                    (k ↦ no_suc_eq_zero e (uniq (suc. e) zero. k h))))))
        (bound zero.)
  | inr. h ↦
      le_from_id (nat_sum K (e ↦ g (suc. e)))
        (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e)))) 1
        (cat Nat (nat_sum K (e ↦ g (suc. e)))
           (nat_add zero. (nat_sum K (e ↦ g (suc. e))))
           (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e))))
           (inv Nat (nat_add zero. (nat_sum K (e ↦ g (suc. e))))
              (nat_sum K (e ↦ g (suc. e)))
              (nat_add_zero_left (nat_sum K (e ↦ g (suc. e)))))
           (ap (x ↦ nat_add x (nat_sum K (e ↦ g (suc. e))))
              (inv Nat (g zero.) zero. (zero_from_not_pos (g zero.) h))))
        (nat_sum_le_one K (e ↦ g (suc. e)) (e ↦ bound (suc. e))
           (e e' k k' ↦ suc_injective e e' (uniq (suc. e) (suc. e') k k')))]]

def nat_sum_pos (K : Nat) (g : Nat → Nat) (h : Le 1 (nat_sum K g))
  : Pair Nat (e ↦ Le 1 (g e))
  ≔ match K [
| zero. ↦ match h [ ]
| suc. K ↦ match le_dec 1 (g zero.) [
  | inl. k ↦ (zero., k)
  | inr. k ↦
      let p
        ≔ nat_sum_pos K (e ↦ g (suc. e))
            (le_from_id_upper 1
               (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e))))
               (nat_sum K (e ↦ g (suc. e)))
               (cat Nat (nat_add (g zero.) (nat_sum K (e ↦ g (suc. e))))
                  (nat_add zero. (nat_sum K (e ↦ g (suc. e))))
                  (nat_sum K (e ↦ g (suc. e)))
                  (ap (x ↦ nat_add x (nat_sum K (e ↦ g (suc. e))))
                     (zero_from_not_pos (g zero.) k))
                  (nat_add_zero_left (nat_sum K (e ↦ g (suc. e))))) h) in
      (suc. (p .fst), p .snd)]]

def nat_sum_delta (K x : Nat) (h : Le (suc. x) K)
  : Id Nat (nat_sum K (e ↦ nat_delta x e)) 1
  ≔ match K [
| zero. ↦ match h [ ]
| suc. K ↦ match x [
  | zero. ↦
      ap (nat_add 1) (nat_sum_zero_from K (e ↦ zero.) (e ↦ refl zero.))
  | suc. x ↦ ap (nat_add zero.) (nat_sum_delta K x h)]]

def nat_sum_delta_suc (K x : Nat) (h : Le x K)
  : Id Nat (nat_sum K (e ↦ nat_delta x (suc. e))) (nat_sign x)
  ≔ match x [
| zero. ↦ nat_sum_zero_from K (e ↦ zero.) (e ↦ refl zero.)
| suc. x ↦ nat_sum_delta K x h]

def nat_sum_mul_delta_suc (K x : Nat) (h : Le x K)
  : Id Nat (nat_sum K (e ↦ nat_mul (suc. e) (nat_delta x (suc. e)))) x
  ≔ calc
  nat_sum K (e ↦ nat_mul (suc. e) (nat_delta x (suc. e)))
  = nat_sum K (e ↦ nat_mul x (nat_delta x (suc. e)))
      by nat_sum_ext K (e ↦ nat_mul (suc. e) (nat_delta x (suc. e)))
           (e ↦ nat_mul x (nat_delta x (suc. e)))
           (e ↦ nat_mul_delta x (suc. e))
  = nat_mul x (nat_sum K (e ↦ nat_delta x (suc. e)))
      by nat_sum_mul_left K x (e ↦ nat_delta x (suc. e))
  = nat_mul x (nat_sign x)
      by ap (nat_mul x) (nat_sum_delta_suc K x h)
  = x
      by nat_mul_sign x ∎

def nat_sum_delta_ind (h y : Nat)
  : Id Nat (nat_sum h (e ↦ nat_delta y e)) (nat_lt_ind y h)
  ≔ match h [
| zero. ↦ match y [ zero. ↦ refl zero. | suc. _ ↦ refl zero. ]
| suc. h ↦ match y [
  | zero. ↦
      ap (nat_add 1)
        (nat_sum_zero_from h (e ↦ nat_delta zero. (suc. e))
           (e ↦ refl zero.))
  | suc. y ↦
      cat Nat (nat_add zero. (nat_sum h (e ↦ nat_delta y e)))
        (nat_sum h (e ↦ nat_delta y e)) (nat_lt_ind y h)
        (nat_add_zero_left (nat_sum h (e ↦ nat_delta y e)))
        (nat_sum_delta_ind h y)]]

def delta_sum_lt (h x : Nat)
  : Id Nat (suc. (nat_sum h (e ↦ nat_delta x (suc. e))))
      (nat_add (nat_lt_ind x (suc. h)) (nat_sign x))
  ≔ match x [
| zero. ↦
    ap (y ↦ suc. y)
      (nat_sum_zero_from h (e ↦ nat_delta zero. (suc. e)) (e ↦ refl zero.))
| suc. y ↦ ap (z ↦ suc. z) (nat_sum_delta_ind h y)]

def nat_sum_telescope (K : Nat) (g h k : Nat → Nat)
  (step : (t : Nat)
          → Id Nat (nat_add (g (suc. t)) (h t)) (nat_add (g t) (k t)))
  : Id Nat (nat_add (g K) (nat_sum K h)) (nat_add (g zero.) (nat_sum K k))
  ≔ match K [
| zero. ↦ refl (g zero.)
| suc. K ↦ calc
    nat_add (g (suc. K)) (nat_add (h zero.) (nat_sum K (t ↦ h (suc. t))))
    = nat_add (h zero.) (nat_add (g (suc. K)) (nat_sum K (t ↦ h (suc. t))))
        by nat_add_left_comm (g (suc. K)) (h zero.)
             (nat_sum K (t ↦ h (suc. t)))
    = nat_add (h zero.) (nat_add (g 1) (nat_sum K (t ↦ k (suc. t))))
        by ap (nat_add (h zero.))
             (nat_sum_telescope K (t ↦ g (suc. t)) (t ↦ h (suc. t))
                (t ↦ k (suc. t)) (t ↦ step (suc. t)))
    = nat_add (g 1) (nat_add (h zero.) (nat_sum K (t ↦ k (suc. t))))
        by nat_add_left_comm (h zero.) (g 1) (nat_sum K (t ↦ k (suc. t)))
    = nat_add (nat_add (g 1) (h zero.)) (nat_sum K (t ↦ k (suc. t)))
        by ← nat_add_assoc (g 1) (h zero.) (nat_sum K (t ↦ k (suc. t)))
    = nat_add (nat_add (g zero.) (k zero.)) (nat_sum K (t ↦ k (suc. t)))
        by ap (x ↦ nat_add x (nat_sum K (t ↦ k (suc. t)))) (step zero.)
    = nat_add (g zero.) (nat_add (k zero.) (nat_sum K (t ↦ k (suc. t))))
        by nat_add_assoc (g zero.) (k zero.) (nat_sum K (t ↦ k (suc. t))) ∎]

{` Sums over compositions: sum_compositions k s P adds P over the vectors
of k numbers that add up to s, choosing the first entry x ≤ s and then a
vector of k − 1 numbers that add up to s − x. `}
def sum_compositions (k s : Nat) (P : (Fin k → Nat) → Nat) : Nat
  ≔ match k [
| zero. ↦ match s [ zero. ↦ P (e ↦ absurd Nat e) | suc. _ ↦ zero. ]
| suc. k ↦
    nat_sum (suc. s)
      (x ↦
       sum_compositions k (nat_sub s x)
         (f ↦ P (o ↦ match o [ none. ↦ x | some. i ↦ f i ])))]

{` Fin n is a set, by encode–decode. FinCode n x y is Unit when x and y
are the same element and Empty otherwise. Decoding after encoding is the
identity by matching on the identification itself: the cases are the
constructors none. and some. acting on identifications, so no path
induction is needed. `}
def FinCode (n : Nat) (x y : Fin n) : Type ≔ match n [
| zero. ↦ match x [ ]
| suc. n ↦ match x, y [
  | none., none. ↦ Unit
  | none., some. _ ↦ Empty
  | some. _, none. ↦ Empty
  | some. x, some. y ↦ FinCode n x y]]

def fin_code_prop (n : Nat) (x y : Fin n) : IsProp (FinCode n x y)
  ≔ match n [
| zero. ↦ match x [ ]
| suc. n ↦ match x, y [
  | none., none. ↦ c d ↦ refl ()
  | none., some. _ ↦ c ↦ match c [ ]
  | some. _, none. ↦ c ↦ match c [ ]
  | some. x, some. y ↦ fin_code_prop n x y]]

def fin_encode (n : Nat) (x y : Fin n) (p : Id (Fin n) x y) : FinCode n x y
  ≔ match n [
| zero. ↦ match x [ ]
| suc. n ↦ match p [ none. ⤇ () | some. q ⤇ fin_encode n q.0 q.1 q.2 ]]

def fin_decode (n : Nat) (x y : Fin n) (c : FinCode n x y) : Id (Fin n) x y
  ≔ match n [
| zero. ↦ match x [ ]
| suc. n ↦ match x, y [
  | none., none. ↦ refl (none. : Fin (suc. n))
  | none., some. _ ↦ match c [ ]
  | some. _, none. ↦ match c [ ]
  | some. x, some. y ↦ some. (fin_decode n x y c)]]

def fin_decode_encode (n : Nat) (x y : Fin n) (p : Id (Fin n) x y)
  : Id (Id (Fin n) x y) (fin_decode n x y (fin_encode n x y p)) p
  ≔ match n [
| zero. ↦ match x [ ]
| suc. n ↦ match p [
  | none. ⤇ refl _
  | some. q ⤇ some. (fin_decode_encode n q.0 q.1 q.2)]]

def fin_is_set (n : Nat) : IsSet (Fin n)
  ≔ is_set_from_codes (Fin n) (FinCode n) (fin_code_prop n) (fin_encode n)
      (fin_decode n) (fin_decode_encode n)
