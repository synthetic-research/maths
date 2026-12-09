{` Cardinalities of finite types. A type A has k elements when a
bijection from A to Fin k is given (Card): the bijection is part of the
data. A bijection carries the number of elements across (card_bij).

Sums, products and functions out of Fin n have the expected numbers of
elements (card_sum, card_prod, card_pow). They come from bijections from
Fin k + Fin l to Fin (k + l) (fin_add), from Fin k × Fin l to Fin (k l)
(fin_mul), and from the functions Fin n → Fin k to Fin (kⁿ) (fin_pow),
each by induction on its second number, through the bijections from
Option (A + B) to A + Option B, from A × Option B to A × B + A, and from
the functions Option B → A to (B → A) × A.

Removing a point: a bijection f from Option A to Option B gives one from
A to B (option_cancel), which sends a to b when f (some a) is some b,
and to b0 when f (some a) is none and f none is some b0 (punch). This
needs no decidable equality, only matching on the two values of f. So
Fin m and Fin n are in bijection only when m = n (fin_bijective_unique),
and the number of elements of a type is unique (card_unique). And if
A + B has x elements and B has y, then A has x − y (card_cancel,
card_sum_cancel).

The pigeonhole principle: there is no injection from Fin (n + 1) to
Fin n (pigeonhole), so every map from Fin (n + 1) to Fin n sends two
elements to one, which search finds (collision_from_pigeonhole).

Dependent sums: a dependent sum over Fin n has as many elements as its
fibres together (card_pair_fin), so a vector of 0s and 1s is 1 at as
many indices as its sum (card_ones), and a type with a map to Fin n has
as many elements as the fibres of the map together (classify_bijective,
card_classified). `}

import "prelude"
import "id"
import "nat"
import "arith"
import "fin"
import "hlevel"
import "perm"

{` Bijections between sums, products and function types, and
post-composition with a bijection. `}
def sum_map (A A' B B' : Type) (f : A → A') (g : B → B') (x : Sum A B)
  : Sum A' B'
  ≔ match x [ inl. a ↦ inl. (f a) | inr. b ↦ inr. (g b) ]

def sum_map_bijective (A A' B B' : Type) (f : A → A') (g : B → B')
  (bf : Bijective A A' f) (bg : Bijective B B' g)
  : Bijective (Sum A B) (Sum A' B') (sum_map A A' B B' f g)
  ≔ bijective_from_inverse (Sum A B) (Sum A' B') (sum_map A A' B B' f g)
      (sum_map A' A B' B (bij_inv A A' f bf) (bij_inv B B' g bg))
      (x ↦
       match x [
       | inl. a ↦ inl. (bij_inv_left A A' f bf a)
       | inr. b ↦ inr. (bij_inv_left B B' g bg b)])
      (y ↦
       match y [
       | inl. a ↦ inl. (bij_inv_right A A' f bf a)
       | inr. b ↦ inr. (bij_inv_right B B' g bg b)])

def prod_map (A A' B B' : Type) (f : A → A') (g : B → B') (x : Prod A B)
  : Prod A' B'
  ≔ (f (x .fst), g (x .snd))

def prod_map_bijective (A A' B B' : Type) (f : A → A') (g : B → B')
  (bf : Bijective A A' f) (bg : Bijective B B' g)
  : Bijective (Prod A B) (Prod A' B') (prod_map A A' B B' f g)
  ≔ bijective_from_inverse (Prod A B) (Prod A' B') (prod_map A A' B B' f g)
      (prod_map A' A B' B (bij_inv A A' f bf) (bij_inv B B' g bg))
      (x ↦
       (bij_inv_left A A' f bf (x .fst), bij_inv_left B B' g bg (x .snd)))
      (y ↦
       (bij_inv_right A A' f bf (y .fst), bij_inv_right B B' g bg (y .snd)))

def post_bijective (C A B : Type) (f : A → B) (bf : Bijective A B f)
  : Bijective (C → A) (C → B) (g ↦ x ↦ f (g x))
  ≔ bijective_from_inverse (C → A) (C → B) (g ↦ x ↦ f (g x))
      (h ↦ x ↦ bij_inv A B f bf (h x))
      (g ↦
       funext C A (x ↦ bij_inv A B f bf (f (g x))) g
         (x ↦ bij_inv_left A B f bf (g x)))
      (h ↦
       funext C B (x ↦ f (bij_inv A B f bf (h x))) h
         (x ↦ bij_inv_right A B f bf (h x)))

def option_fun_split (A B : Type) (f : Option B → A) : Prod (B → A) A ≔ (
  b ↦ f (some. b),
  f none.)

def option_fun_join (A B : Type) (p : Prod (B → A) A) (x : Option B) : A
  ≔ match x [ none. ↦ p .snd | some. b ↦ p .fst b ]

def option_fun_split_bijective (A B : Type)
  : Bijective (Option B → A) (Prod (B → A) A) (option_fun_split A B)
  ≔ bijective_from_inverse (Option B → A) (Prod (B → A) A)
      (option_fun_split A B) (option_fun_join A B)
      (f ↦
       funext (Option B) A (option_fun_join A B (option_fun_split A B f)) f
         (x ↦
          match x [ none. ↦ refl (f none.) | some. b ↦ refl (f (some. b)) ]))
      (p ↦ refl p)

def prod_option_split (A B : Type) (a : A) (o : Option B)
  : Sum (Prod A B) A
  ≔ match o [ none. ↦ inr. a | some. b ↦ inl. (a, b) ]

def prod_option_join (A B : Type) (s : Sum (Prod A B) A)
  : Prod A (Option B)
  ≔ match s [ inl. p ↦ (p .fst, some. (p .snd)) | inr. a ↦ (a, none.) ]

def prod_option_split_join (A B : Type) (a : A) (o : Option B)
  : Id (Prod A (Option B))
      (prod_option_join A B (prod_option_split A B a o)) (a, o)
  ≔ match o [ none. ↦ refl (a, none.) | some. b ↦ refl (a, some. b) ]

def prod_option_bijective (A B : Type)
  : Bijective (Prod A (Option B)) (Sum (Prod A B) A)
      (x ↦ prod_option_split A B (x .fst) (x .snd))
  ≔ bijective_from_inverse (Prod A (Option B)) (Sum (Prod A B) A)
      (x ↦ prod_option_split A B (x .fst) (x .snd)) (prod_option_join A B)
      (x ↦ prod_option_split_join A B (x .fst) (x .snd))
      (s ↦ match s [ inl. p ↦ refl (inl. p) | inr. a ↦ refl (inr. a) ])

def sum_option_join (A B : Type) (x : Sum A (Option B)) : Option (Sum A B)
  ≔ match x [
| inl. a ↦ some. (inl. a)
| inr. o ↦ match o [ none. ↦ none. | some. b ↦ some. (inr. b) ]]

def sum_option_split (A B : Type) (o : Option (Sum A B)) : Sum A (Option B)
  ≔ match o [
| none. ↦ inr. none.
| some. s ↦ match s [ inl. a ↦ inl. a | inr. b ↦ inr. (some. b) ]]

def sum_option_split_bijective (A B : Type)
  : Bijective (Option (Sum A B)) (Sum A (Option B)) (sum_option_split A B)
  ≔ bijective_from_inverse (Option (Sum A B)) (Sum A (Option B))
      (sum_option_split A B) (sum_option_join A B)
      (o ↦
       match o [
       | none. ↦ refl none.
       | some. s ↦ match s [
         | inl. a ↦ refl (some. (inl. a))
         | inr. b ↦ refl (some. (inr. b))]])
      (x ↦
       match x [
       | inl. a ↦ refl (inl. a)
       | inr. o ↦ match o [
         | none. ↦ refl (inr. none.)
         | some. b ↦ refl (inr. (some. b))]])

def sum_empty_bijective (A : Type) : Bijective A (Sum A Empty) (a ↦ inl. a)
  ≔ bijective_from_inverse A (Sum A Empty) (a ↦ inl. a)
      (s ↦ match s [ inl. a ↦ a | inr. e ↦ match e [ ] ]) (a ↦ refl a)
      (s ↦ match s [ inl. a ↦ refl (inl. a) | inr. e ↦ match e [ ] ])

{` Sums, products and powers of Fin. `}
def fin_add (k l : Nat) (x : Sum (Fin k) (Fin l)) : Fin (nat_add k l)
  ≔ match l [
| zero. ↦ match x [ inl. i ↦ i | inr. e ↦ match e [ ] ]
| suc. l ↦ match x [
  | inl. i ↦ some. (fin_add k l (inl. i))
  | inr. j ↦ match j [
    | none. ↦ none.
    | some. j ↦ some. (fin_add k l (inr. j))]]]

def sum_shift (k l : Nat) (s : Sum (Fin k) (Fin l))
  : Sum (Fin k) (Fin (suc. l))
  ≔ match s [ inl. i ↦ inl. i | inr. j ↦ inr. (some. j) ]

def fin_split (k l : Nat) (x : Fin (nat_add k l)) : Sum (Fin k) (Fin l)
  ≔ match l [
| zero. ↦ inl. x
| suc. l ↦ match x [
  | none. ↦ inr. none.
  | some. x ↦ sum_shift k l (fin_split k l x)]]

def fin_add_shift (k l : Nat) (s : Sum (Fin k) (Fin l))
  : Id (Fin (suc. (nat_add k l))) (fin_add k (suc. l) (sum_shift k l s))
      (some. (fin_add k l s))
  ≔ match s [
| inl. i ↦ refl (some. (fin_add k l (inl. i)))
| inr. j ↦ refl (some. (fin_add k l (inr. j)))]

def fin_add_split (k l : Nat) (x : Fin (nat_add k l))
  : Id (Fin (nat_add k l)) (fin_add k l (fin_split k l x)) x
  ≔ match l [
| zero. ↦ refl x
| suc. l ↦ match x [
  | none. ↦ refl none.
  | some. x ↦
      cat (Fin (suc. (nat_add k l)))
        (fin_add k (suc. l) (sum_shift k l (fin_split k l x)))
        (some. (fin_add k l (fin_split k l x))) (some. x)
        (fin_add_shift k l (fin_split k l x)) (some. (fin_add_split k l x))]]

def fin_split_add (k l : Nat) (s : Sum (Fin k) (Fin l))
  : Id (Sum (Fin k) (Fin l)) (fin_split k l (fin_add k l s)) s
  ≔ match l [
| zero. ↦ match s [ inl. i ↦ refl (inl. i) | inr. e ↦ match e [ ] ]
| suc. l ↦ match s [
  | inl. i ↦ ap (sum_shift k l) (fin_split_add k l (inl. i))
  | inr. j ↦ match j [
    | none. ↦ refl (inr. none.)
    | some. j ↦ ap (sum_shift k l) (fin_split_add k l (inr. j))]]]

def fin_add_bijective (k l : Nat)
  : Bijective (Sum (Fin k) (Fin l)) (Fin (nat_add k l)) (fin_add k l)
  ≔ bijective_from_inverse (Sum (Fin k) (Fin l)) (Fin (nat_add k l))
      (fin_add k l) (fin_split k l) (fin_split_add k l) (fin_add_split k l)

def fin_mul (k l : Nat) : Prod (Fin k) (Fin l) → Fin (nat_mul k l)
  ≔ match l [
| zero. ↦ x ↦ x .snd
| suc. l ↦ x ↦
    fin_add (nat_mul k l) k
      (sum_map (Prod (Fin k) (Fin l)) (Fin (nat_mul k l)) (Fin k) (Fin k)
         (fin_mul k l) (i ↦ i)
         (prod_option_split (Fin k) (Fin l) (x .fst) (x .snd)))]

def fin_mul_bijective (k l : Nat)
  : Bijective (Prod (Fin k) (Fin l)) (Fin (nat_mul k l)) (fin_mul k l)
  ≔ match l [
| zero. ↦
    bijective_from_inverse (Prod (Fin k) Empty) Empty (x ↦ x .snd)
      (e ↦ match e [ ]) (x ↦ match x .snd [ ]) (e ↦ match e [ ])
| suc. l ↦
    bijective_comp (Prod (Fin k) (Fin (suc. l)))
      (Sum (Prod (Fin k) (Fin l)) (Fin k)) (Fin (nat_mul k (suc. l)))
      (x ↦ prod_option_split (Fin k) (Fin l) (x .fst) (x .snd))
      (s ↦
       fin_add (nat_mul k l) k
         (sum_map (Prod (Fin k) (Fin l)) (Fin (nat_mul k l)) (Fin k)
            (Fin k) (fin_mul k l) (i ↦ i) s))
      (prod_option_bijective (Fin k) (Fin l))
      (bijective_comp (Sum (Prod (Fin k) (Fin l)) (Fin k))
         (Sum (Fin (nat_mul k l)) (Fin k)) (Fin (nat_mul k (suc. l)))
         (sum_map (Prod (Fin k) (Fin l)) (Fin (nat_mul k l)) (Fin k)
            (Fin k) (fin_mul k l) (i ↦ i)) (fin_add (nat_mul k l) k)
         (sum_map_bijective (Prod (Fin k) (Fin l)) (Fin (nat_mul k l))
            (Fin k) (Fin k) (fin_mul k l) (i ↦ i) (fin_mul_bijective k l)
            (bijective_id (Fin k))) (fin_add_bijective (nat_mul k l) k))]

def fin_pow (k n : Nat) : (Fin n → Fin k) → Fin (npow k n) ≔ match n [
| zero. ↦ _ ↦ none.
| suc. n ↦ f ↦
    fin_mul (npow k n) k
      (prod_map (Fin n → Fin k) (Fin (npow k n)) (Fin k) (Fin k)
         (fin_pow k n) (i ↦ i) (option_fun_split (Fin k) (Fin n) f))]

def fin_pow_bijective (k n : Nat)
  : Bijective (Fin n → Fin k) (Fin (npow k n)) (fin_pow k n)
  ≔ match n [
| zero. ↦
    bijective_from_inverse (Empty → Fin k) (Option Empty) (_ ↦ none.)
      (_ ↦ e ↦ absurd (Fin k) e)
      (f ↦ funext Empty (Fin k) (e ↦ absurd (Fin k) e) f (e ↦ match e [ ]))
      (y ↦ match y [ none. ↦ refl none. | some. e ↦ match e [ ] ])
| suc. n ↦
    bijective_comp (Fin (suc. n) → Fin k) (Prod (Fin n → Fin k) (Fin k))
      (Fin (npow k (suc. n))) (option_fun_split (Fin k) (Fin n))
      (p ↦
       fin_mul (npow k n) k
         (prod_map (Fin n → Fin k) (Fin (npow k n)) (Fin k) (Fin k)
            (fin_pow k n) (i ↦ i) p))
      (option_fun_split_bijective (Fin k) (Fin n))
      (bijective_comp (Prod (Fin n → Fin k) (Fin k))
         (Prod (Fin (npow k n)) (Fin k)) (Fin (npow k (suc. n)))
         (prod_map (Fin n → Fin k) (Fin (npow k n)) (Fin k) (Fin k)
            (fin_pow k n) (i ↦ i)) (fin_mul (npow k n) k)
         (prod_map_bijective (Fin n → Fin k) (Fin (npow k n)) (Fin k)
            (Fin k) (fin_pow k n) (i ↦ i) (fin_pow_bijective k n)
            (bijective_id (Fin k))) (fin_mul_bijective (npow k n) k))]

{` Removing a point. `}
def punch (B : Type) (p q : Option B) (ne : Not (Id (Option B) q p)) : B
  ≔ match p, q [
| none., none. ↦ absurd B (ne (refl none.))
| none., some. c ↦ c
| some. c0, none. ↦ c0
| some. _, some. c ↦ c]

def punch_injective (B : Type) (p q q' : Option B)
  (ne : Not (Id (Option B) q p)) (ne' : Not (Id (Option B) q' p))
  (e : Id B (punch B p q ne) (punch B p q' ne'))
  : Id (Option B) q q'
  ≔ match p, q, q' [
| none., none., _ ↦ match ne (refl none.) [ ]
| none., some. _, none. ↦ match ne' (refl none.) [ ]
| none., some. _, some. _ ↦ some. e
| some. _, none., none. ↦ refl none.
| some. c0, none., some. c1 ↦ match ne' (some. (inv B c0 c1 e)) [ ]
| some. _, some. _, none. ↦ match ne (some. e) [ ]
| some. _, some. _, some. _ ↦ some. e]

def punch_some (B : Type) (p q : Option B) (b : B)
  (ne : Not (Id (Option B) q p)) (e : Id (Option B) q (some. b))
  : Id B (punch B p q ne) b
  ≔ match p, q [
| none., none. ↦ match no_none_eq_some B b e [ ]
| none., some. c ↦ some_injective B c b e
| some. _, none. ↦ match no_none_eq_some B b e [ ]
| some. _, some. c ↦ some_injective B c b e]

def punch_none (B : Type) (p q : Option B) (b : B)
  (ne : Not (Id (Option B) q p)) (ep : Id (Option B) p (some. b))
  (eq : Id (Option B) q none.)
  : Id B (punch B p q ne) b
  ≔ match p, q [
| none., _ ↦ match no_none_eq_some B b ep [ ]
| some. c0, none. ↦ some_injective B c0 b ep
| some. _, some. c ↦ match no_some_eq_none B c eq [ ]]

def option_cancel_ne (A B : Type) (f : Option A → Option B)
  (bf : Bijective (Option A) (Option B) f) (a : A)
  : Not (Id (Option B) (f (some. a)) (f none.))
  ≔ e ↦ no_some_eq_none A a (bf .fst (some. a) none. e)

def option_cancel (A B : Type) (f : Option A → Option B)
  (bf : Bijective (Option A) (Option B) f) (a : A)
  : B
  ≔ punch B (f none.) (f (some. a)) (option_cancel_ne A B f bf a)

def option_cancel_onto_none (A B : Type) (f : Option A → Option B)
  (bf : Bijective (Option A) (Option B) f) (b : B)
  (en : Id (Option B) (f none.) (some. b)) (x : Option A)
  (ex : Id (Option B) (f x) none.)
  : Pair A (a ↦ Id B (option_cancel A B f bf a) b)
  ≔ match x [
| none. ↦
  match
    no_some_eq_none B b
      (cat (Option B) (some. b) (f none.) none.
         (inv (Option B) (f none.) (some. b) en) ex) [ ]
| some. a ↦ (
    a,
    punch_none B (f none.) (f (some. a)) b (option_cancel_ne A B f bf a) en
      ex)]

def option_cancel_onto (A B : Type) (f : Option A → Option B)
  (bf : Bijective (Option A) (Option B) f) (b : B) (x : Option A)
  (ex : Id (Option B) (f x) (some. b))
  : Pair A (a ↦ Id B (option_cancel A B f bf a) b)
  ≔ match x [
| none. ↦
    option_cancel_onto_none A B f bf b ex (bf .snd none. .fst)
      (bf .snd none. .snd)
| some. a ↦ (
    a,
    punch_some B (f none.) (f (some. a)) b (option_cancel_ne A B f bf a) ex)]

def option_cancel_bijective (A B : Type) (f : Option A → Option B)
  (bf : Bijective (Option A) (Option B) f)
  : Bijective A B (option_cancel A B f bf)
  ≔ (
  a a' e ↦
    some_injective A a a'
      (bf .fst (some. a) (some. a')
         (punch_injective B (f none.) (f (some. a)) (f (some. a'))
            (option_cancel_ne A B f bf a) (option_cancel_ne A B f bf a') e)),
  b ↦
    option_cancel_onto A B f bf b (bf .snd (some. b) .fst)
      (bf .snd (some. b) .snd))

{` The pigeonhole principle. An injection from Option A to Option B gives
one from A to B (option_drop), with the same punch as option_cancel.
So there is no injection from Fin (n + 1) to Fin n (pigeonhole), and
every map from Fin (n + 1) to Fin n sends two different elements to the
same element, which search finds (collision_from_pigeonhole). `}
def option_drop_ne (A B : Type) (f : Option A → Option B)
  (inj : Injective (Option A) (Option B) f) (a : A)
  : Not (Id (Option B) (f (some. a)) (f none.))
  ≔ e ↦ no_some_eq_none A a (inj (some. a) none. e)

def option_drop (A B : Type) (f : Option A → Option B)
  (inj : Injective (Option A) (Option B) f) (a : A)
  : B
  ≔ punch B (f none.) (f (some. a)) (option_drop_ne A B f inj a)

def option_drop_injective (A B : Type) (f : Option A → Option B)
  (inj : Injective (Option A) (Option B) f)
  : Injective A B (option_drop A B f inj)
  ≔ a a' e ↦
    some_injective A a a'
      (inj (some. a) (some. a')
         (punch_injective B (f none.) (f (some. a)) (f (some. a'))
            (option_drop_ne A B f inj a) (option_drop_ne A B f inj a') e))

def pigeonhole (n : Nat) (f : Fin (suc. n) → Fin n)
  (inj : Injective (Fin (suc. n)) (Fin n) f)
  : Empty
  ≔ match n [
| zero. ↦ f none.
| suc. n ↦
    pigeonhole n (option_drop (Fin (suc. n)) (Fin n) f inj)
      (option_drop_injective (Fin (suc. n)) (Fin n) f inj)]

def collision_from_pigeonhole (n : Nat) (f : Fin (suc. n) → Fin n)
  : Pair (Fin (suc. n)) (Collision (suc. n) n f)
  ≔ match
      fin_search (suc. n) (Collision (suc. n) n f)
        (collision_dec (suc. n) n f) [
| inl. c ↦ c
| inr. g ↦
    absurd (Pair (Fin (suc. n)) (Collision (suc. n) n f))
      (pigeonhole n f (injective_from_no_collision (suc. n) n f g))]

{` Fin m and Fin n are in bijection only when m = n. `}
def fin_bijective_unique (m n : Nat) (f : Fin m → Fin n)
  (bf : Bijective (Fin m) (Fin n) f)
  : Id Nat m n
  ≔ match m, n [
| zero., zero. ↦ refl zero.
| zero., suc. _ ↦ match bf .snd none. .fst [ ]
| suc. _, zero. ↦ match f none. [ ]
| suc. m, suc. n ↦
    ap (k ↦ suc. k)
      (fin_bijective_unique m n (option_cancel (Fin m) (Fin n) f bf)
         (option_cancel_bijective (Fin m) (Fin n) f bf))]

{` Numbers of elements. `}
def Card (A : Type) (k : Nat) : Type
  ≔ Pair (A → Fin k) (f ↦ Bijective A (Fin k) f)

def card_fin (k : Nat) : Card (Fin k) k ≔ (x ↦ x, bijective_id (Fin k))

def card_bij (A B : Type) (k : Nat) (f : A → B) (bf : Bijective A B f)
  (c : Card B k)
  : Card A k
  ≔ (x ↦ c .fst (f x), bijective_comp A B (Fin k) f (c .fst) bf (c .snd))

def card_unique (A : Type) (k l : Nat) (c : Card A k) (d : Card A l)
  : Id Nat k l
  ≔ fin_bijective_unique k l
      (x ↦ d .fst (bij_inv A (Fin k) (c .fst) (c .snd) x))
      (bijective_comp (Fin k) A (Fin l)
         (bij_inv A (Fin k) (c .fst) (c .snd)) (d .fst)
         (bijective_inv A (Fin k) (c .fst) (c .snd)) (d .snd))

def card_sum (A B : Type) (k l : Nat) (ca : Card A k) (cb : Card B l)
  : Card (Sum A B) (nat_add k l)
  ≔ card_bij (Sum A B) (Sum (Fin k) (Fin l)) (nat_add k l)
      (sum_map A (Fin k) B (Fin l) (ca .fst) (cb .fst))
      (sum_map_bijective A (Fin k) B (Fin l) (ca .fst) (cb .fst) (ca .snd)
         (cb .snd)) (fin_add k l, fin_add_bijective k l)

def card_prod (A B : Type) (k l : Nat) (ca : Card A k) (cb : Card B l)
  : Card (Prod A B) (nat_mul k l)
  ≔ card_bij (Prod A B) (Prod (Fin k) (Fin l)) (nat_mul k l)
      (prod_map A (Fin k) B (Fin l) (ca .fst) (cb .fst))
      (prod_map_bijective A (Fin k) B (Fin l) (ca .fst) (cb .fst) (ca .snd)
         (cb .snd)) (fin_mul k l, fin_mul_bijective k l)

def card_pow (A : Type) (k n : Nat) (ca : Card A k)
  : Card (Fin n → A) (npow k n)
  ≔ card_bij (Fin n → A) (Fin n → Fin k) (npow k n) (g ↦ x ↦ ca .fst (g x))
      (post_bijective (Fin n) A (Fin k) (ca .fst) (ca .snd))
      (fin_pow k n, fin_pow_bijective k n)

{` Cancellation: if A together with y further elements has x elements,
then A has x − y elements. `}
def card_cancel (A : Type) (x y : Nat) (c : Card (Sum A (Fin y)) x)
  : Card A (nat_sub x y)
  ≔ match y [
| zero. ↦ card_bij A (Sum A Empty) x (a ↦ inl. a) (sum_empty_bijective A) c
| suc. y ↦ match x [
  | zero. ↦ match c .fst (inr. none.) [ ]
  | suc. x ↦
      let g : Option (Sum A (Fin y)) → Fin (suc. x)
        ≔ o ↦ c .fst (sum_option_split A (Fin y) o) in
      let bg
        ≔ bijective_comp (Option (Sum A (Fin y))) (Sum A (Fin (suc. y)))
            (Fin (suc. x)) (sum_option_split A (Fin y)) (c .fst)
            (sum_option_split_bijective A (Fin y)) (c .snd) in
      card_cancel A x y
        (option_cancel (Sum A (Fin y)) (Fin x) g bg,
         option_cancel_bijective (Sum A (Fin y)) (Fin x) g bg)]]

def card_sum_cancel (A B : Type) (x y : Nat) (c : Card (Sum A B) x)
  (cb : Card B y)
  : Card A (nat_sub x y)
  ≔ card_cancel A x y
      (card_bij (Sum A (Fin y)) (Sum A B) x
         (sum_map A A (Fin y) B (a ↦ a)
            (bij_inv B (Fin y) (cb .fst) (cb .snd)))
         (sum_map_bijective A A (Fin y) B (a ↦ a)
            (bij_inv B (Fin y) (cb .fst) (cb .snd)) (bijective_id A)
            (bijective_inv B (Fin y) (cb .fst) (cb .snd))) c)

{` Dependent sums over Fin n, and sorting a type by a map to Fin n. The
elements of a family over Option A are those over none. and those over
some. a (pair_option_split). So a dependent sum over Fin n has as many
elements as its fibres together (card_pair_fin). An identification of a
number at most 1 with 1 has as many elements as the number
(card_id_one), so the indices e below K where g e = 1 are as many as the
sum of g over them, when no value of g exceeds 1 (card_ones). A type
with a map c to Fin n is in bijection with the dependent sum over i of
the elements that c sends to i (classify_bijective), so it has as many
elements as those together (card_classified). A type with no elements
has 0 (card_empty). `}
def pair_option_split (A : Type) (P : Option A → Type) (o : Option A)
  (p : P o)
  : Sum (P none.) (Pair A (a ↦ P (some. a)))
  ≔ match o [ none. ↦ inl. p | some. a ↦ inr. (a, p) ]

def pair_option_join (A : Type) (P : Option A → Type)
  (s : Sum (P none.) (Pair A (a ↦ P (some. a))))
  : Pair (Option A) P
  ≔ match s [ inl. p ↦ (none., p) | inr. w ↦ (some. (w .fst), w .snd) ]

def pair_option_join_split (A : Type) (P : Option A → Type) (o : Option A)
  (p : P o)
  : Id (Pair (Option A) P)
      (pair_option_join A P (pair_option_split A P o p)) (o, p)
  ≔ match o [
| none. ↦ refl ((none., p) : Pair (Option A) P)
| some. a ↦ refl ((some. a, p) : Pair (Option A) P)]

def pair_option_split_join (A : Type) (P : Option A → Type)
  (s : Sum (P none.) (Pair A (a ↦ P (some. a))))
  : Id (Sum (P none.) (Pair A (a ↦ P (some. a))))
      (pair_option_split A P (pair_option_join A P s .fst)
         (pair_option_join A P s .snd)) s
  ≔ match s [
| inl. p ↦ refl (inl. p : Sum (P none.) (Pair A (a ↦ P (some. a))))
| inr. w ↦ refl (inr. w : Sum (P none.) (Pair A (a ↦ P (some. a))))]

def pair_option_bijective (A : Type) (P : Option A → Type)
  : Bijective (Pair (Option A) P)
      (Sum (P none.) (Pair A (a ↦ P (some. a))))
      (x ↦ pair_option_split A P (x .fst) (x .snd))
  ≔ bijective_from_inverse (Pair (Option A) P)
      (Sum (P none.) (Pair A (a ↦ P (some. a))))
      (x ↦ pair_option_split A P (x .fst) (x .snd)) (pair_option_join A P)
      (x ↦ pair_option_join_split A P (x .fst) (x .snd))
      (pair_option_split_join A P)

def card_id_one (x : Nat) (h : Le x 1) : Card (Id Nat x 1) x ≔ match x [
| zero. ↦ (
    p ↦ absurd (Fin zero.) (no_zero_eq_suc zero. p),
    (p p' _ ↦ absurd (Id (Id Nat zero. 1) p p') (no_zero_eq_suc zero. p),
     y ↦ match y [ ]))
| suc. x ↦ match x [
  | zero. ↦ (
      _ ↦ none.,
      (p p' _ ↦ nat_is_set 1 1 p p',
       y ↦ match y [
       | none. ↦ (refl 1, refl (none. : Fin 1))
       | some. z ↦ match z [ ]]))
  | suc. _ ↦ match h [ ]]]

def card_pair_fin (n : Nat) (P : Fin n → Type) (k : Fin n → Nat)
  (c : (i : Fin n) → Card (P i) (k i))
  : Card (Pair (Fin n) P) (fin_sum n k)
  ≔ match n [
| zero. ↦ (
    x ↦ match x .fst [ ],
    (x _ _ ↦ match x .fst [ ], y ↦ match y [ ]))
| suc. n ↦
    card_bij (Pair (Fin (suc. n)) P)
      (Sum (P none.) (Pair (Fin n) (i ↦ P (some. i)))) (fin_sum (suc. n) k)
      (x ↦ pair_option_split (Fin n) P (x .fst) (x .snd))
      (pair_option_bijective (Fin n) P)
      (card_sum (P none.) (Pair (Fin n) (i ↦ P (some. i))) (k none.)
         (fin_sum n (i ↦ k (some. i))) (c none.)
         (card_pair_fin n (i ↦ P (some. i)) (i ↦ k (some. i))
            (i ↦ c (some. i))))]

def card_ones (K : Nat) (g : Nat → Nat) (h : (e : Nat) → Le (g e) 1)
  : Card (Pair (Fin K) (e ↦ Id Nat (g (fin_val K e)) 1)) (nat_sum K g)
  ≔ card_pair_fin K (e ↦ Id Nat (g (fin_val K e)) 1) (e ↦ g (fin_val K e))
      (e ↦ card_id_one (g (fin_val K e)) (h (fin_val K e)))

def card_empty (A : Type) (f : A → Empty) : Card A zero. ≔ (
  x ↦ absurd (Fin zero.) (f x),
  (x x' _ ↦ absurd (Id A x x') (f x), y ↦ match y [ ]))

def classify_bijective (X : Type) (n : Nat) (c : X → Fin n)
  : Bijective X (Pair (Fin n) (i ↦ Pair X (x ↦ Id (Fin n) (c x) i)))
      (x ↦ (c x, (x, refl (c x))))
  ≔ (
  x y e ↦ e .snd .fst,
  w ↦
    let x ≔ w .snd .fst in
    let p ≔ w .snd .snd in
    (x,
     (p,
      (refl x,
       is_set_square (Fin n) (fin_is_set n) (c x) (c x) (c x) (w .fst)
         (refl (c x)) p (refl (c x)) p))))

def card_classified (X : Type) (n : Nat) (c : X → Fin n) (k : Fin n → Nat)
  (h : (i : Fin n) → Card (Pair X (x ↦ Id (Fin n) (c x) i)) (k i))
  : Card X (fin_sum n k)
  ≔ card_bij X (Pair (Fin n) (i ↦ Pair X (x ↦ Id (Fin n) (c x) i)))
      (fin_sum n k) (x ↦ (c x, (x, refl (c x)))) (classify_bijective X n c)
      (card_pair_fin n (i ↦ Pair X (x ↦ Id (Fin n) (c x) i)) k h)
