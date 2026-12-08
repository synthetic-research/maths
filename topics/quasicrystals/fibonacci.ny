{` One-dimensional Fibonacci substitution tilings: the finite words.
Long and short tiles are symbols here; their lengths, the golden ratio
and 1, enter in cut_and_project.ny. A word is a list of tiles, and the
Fibonacci substitution is a substitution in the sense of lib/list.ny,
so it preserves concatenation by the general law. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"

def Tile : Type ≔ data [ long. | short. ]

def Word : Type ≔ List Tile

def IsLong (t : Tile) : Type ≔ match t [ long. ↦ Unit | short. ↦ Empty ]

def no_long_eq_short (p : Id Tile long. short.) : Empty
  ≔ tr Tile IsLong long. short. p ()

def no_short_eq_long (p : Id Tile short. long.) : Empty
  ≔ no_long_eq_short (inv Tile short. long. p)

{` Equality of tiles is decidable. `}
def tile_dec (x y : Tile) : Sum (Id Tile x y) (Not (Id Tile x y))
  ≔ match x, y [
| long., long. ↦ inl. (refl long.)
| long., short. ↦ inr. no_long_eq_short
| short., long. ↦ inr. no_short_eq_long
| short., short. ↦ inl. (refl short.)]

{` The substitution L ↦ LS, S ↦ L. `}
def fib_letter (t : Tile) : Word ≔ match t [
| long. ↦ cons. long. (cons. short. nil.)
| short. ↦ cons. long. nil.]

def inflate (w : Word) : Word ≔ substitute Tile Tile fib_letter w

def inflate_append (u v : Word)
  : Id Word (inflate (append Tile u v))
      (append Tile (inflate u) (inflate v))
  ≔ substitute_append Tile Tile fib_letter u v

def iterate (n : Nat) (w : Word) : Word ≔ match n [
| zero. ↦ w
| suc. k ↦ inflate (iterate k w)]

{` The generations W 0 = L, W 1 = LS, W 2 = LSL, … `}
def generation (n : Nat) : Word ≔ iterate n (cons. long. nil.)

def gen_one : Id Word (generation 1) (cons. long. (cons. short. nil.))
  ≔ refl _

def gen_two
  : Id Word (generation 2) (cons. long. (cons. short. (cons. long. nil.)))
  ≔ refl _

def gen_three
  : Id Word (generation 3)
      (cons. long.
         (cons. short. (cons. long. (cons. long. (cons. short. nil.)))))
  ≔ refl _

{` Counting tiles. `}
def long_count (w : Word) : Nat ≔ match w [
| nil. ↦ zero.
| cons. t v ↦ match t [
  | long. ↦ suc. (long_count v)
  | short. ↦ long_count v]]

def short_count (w : Word) : Nat ≔ match w [
| nil. ↦ zero.
| cons. t v ↦ match t [
  | long. ↦ short_count v
  | short. ↦ suc. (short_count v)]]

def length_from_counts (w : Word)
  : Id Nat (length Tile w) (nat_add (long_count w) (short_count w))
  ≔ match w [
| nil. ↦ zero.
| cons. t v ↦ match t [
  | long. ↦
      cat Nat (suc. (length Tile v))
        (suc. (nat_add (long_count v) (short_count v)))
        (nat_add (suc. (long_count v)) (short_count v))
        (suc. (length_from_counts v))
        (inv Nat (nat_add (suc. (long_count v)) (short_count v))
           (suc. (nat_add (long_count v) (short_count v)))
           (nat_add_suc_left (long_count v) (short_count v)))
  | short. ↦ suc. (length_from_counts v)]]

{` Each input tile contributes one long tile, and exactly the long input
tiles contribute a short tile. Together with length_from_counts this is
the substitution matrix with rows (1, 1) and (1, 0): after substitution
there are l + s long tiles and l short ones. `}
def longs_after_inflate (w : Word)
  : Id Nat (long_count (inflate w)) (length Tile w)
  ≔ match w [
| nil. ↦ zero.
| cons. t v ↦ match t [
  | long. ↦ suc. (longs_after_inflate v)
  | short. ↦ suc. (longs_after_inflate v)]]

def shorts_after_inflate (w : Word)
  : Id Nat (short_count (inflate w)) (long_count w)
  ≔ match w [
| nil. ↦ zero.
| cons. t v ↦ match t [
  | long. ↦ suc. (shorts_after_inflate v)
  | short. ↦ shorts_after_inflate v]]

def matrix_law (w : Word)
  : Prod
      (Id Nat (long_count (inflate w))
         (nat_add (long_count w) (short_count w)))
      (Id Nat (short_count (inflate w)) (long_count w))
  ≔ (
  cat Nat (long_count (inflate w)) (length Tile w)
    (nat_add (long_count w) (short_count w)) (longs_after_inflate w)
    (length_from_counts w),
  shorts_after_inflate w)

{` Generation n has fib (n + 1) long tiles, fib n short tiles and
fib (n + 2) tiles in all. `}
def GenerationCounts (n : Nat) : Type ≔ sig (
  longs : Id Nat (long_count (generation n)) (fib (suc. n)),
  shorts : Id Nat (short_count (generation n)) (fib n) )

def generation_counts (n : Nat) : GenerationCounts n ≔ match n [
| zero. ↦ (longs ≔ refl (1 : Nat), shorts ≔ zero.)
| suc. n ↦
    let c ≔ generation_counts n in
    (longs ≔ calc
       long_count (inflate (generation n))
       = nat_add (long_count (generation n)) (short_count (generation n))
           by matrix_law (generation n) .fst
       = nat_add (fib (suc. n)) (short_count (generation n))
           by ap (x ↦ nat_add x (short_count (generation n))) (c .longs)
       = nat_add (fib (suc. n)) (fib n)
           by ap (nat_add (fib (suc. n))) (c .shorts) ∎,
     shorts ≔
       cat Nat (short_count (inflate (generation n)))
         (long_count (generation n)) (fib (suc. n))
         (shorts_after_inflate (generation n)) (c .longs))]

def generation_length (n : Nat)
  : Id Nat (length Tile (generation n)) (fib (suc. (suc. n)))
  ≔ calc
  length Tile (generation n)
  = nat_add (long_count (generation n)) (short_count (generation n))
      by length_from_counts (generation n)
  = nat_add (fib (suc. n)) (short_count (generation n))
      by ap (x ↦ nat_add x (short_count (generation n)))
           (generation_counts n .longs)
  = nat_add (fib (suc. n)) (fib n)
      by ap (nat_add (fib (suc. n))) (generation_counts n .shorts) ∎

{` Independent closed calculations of the counts in generation six. `}
def gen_six_long_count : Id Nat (long_count (generation 6)) 13 ≔ refl _

def gen_six_short_count : Id Nat (short_count (generation 6)) 8 ≔ refl _

def gen_six_length : Id Nat (length Tile (generation 6)) 21 ≔ refl _

{` The recurrence W (n + 2) = W (n + 1) W n. Iterating the substitution
preserves concatenation, and W (n + 2) is the image of LS = L · S. `}
def iterate_append (k : Nat) (u v : Word)
  : Id Word (iterate k (append Tile u v))
      (append Tile (iterate k u) (iterate k v))
  ≔ match k [
| zero. ↦ refl (append Tile u v)
| suc. k ↦
    cat Word (inflate (iterate k (append Tile u v)))
      (inflate (append Tile (iterate k u) (iterate k v)))
      (append Tile (inflate (iterate k u)) (inflate (iterate k v)))
      (ap inflate (iterate_append k u v))
      (inflate_append (iterate k u) (iterate k v))]

def iterate_suc (k : Nat) (w : Word)
  : Id Word (iterate (suc. k) w) (iterate k (inflate w))
  ≔ match k [
| zero. ↦ refl (inflate w)
| suc. k ↦ ap inflate (iterate_suc k w)]

def generation_recurrence (n : Nat)
  : Id Word (generation (suc. (suc. n)))
      (append Tile (generation (suc. n)) (generation n))
  ≔ calc
  generation (suc. (suc. n))
  = iterate (suc. n) (append Tile (cons. long. nil.) (cons. short. nil.))
      by iterate_suc (suc. n) (cons. long. nil.)
  = append Tile (generation (suc. n))
      (iterate (suc. n) (cons. short. nil.))
      by iterate_append (suc. n) (cons. long. nil.) (cons. short. nil.)
  = append Tile (generation (suc. n)) (generation n)
      by ap (append Tile (generation (suc. n)))
           (iterate_suc n (cons. short. nil.)) ∎

{` Each generation is a prefix of the next, so the generations converge
to one infinite word. `}
def generation_prefix (n : Nat)
  : IsPrefix Tile (generation n) (generation (suc. n))
  ≔ match n [
| zero. ↦ (cons. short. nil., refl _)
| suc. m ↦ (
    generation m,
    inv Word (generation (suc. (suc. m)))
      (append Tile (generation (suc. m)) (generation m))
      (generation_recurrence m))]

{` W n W (n + 1) and W (n + 1) W n differ only in their last two
letters, which are LS in one and SL in the other: the local
rearrangement LS ↔ SL of a phason flip. `}
def NearCommute (u v : Word) : Type ≔ sig (
  stem : Word,
  first : Tile,
  second : Tile,
  apart : Not (Id Tile first second),
  forward : Id Word (append Tile u v)
              (append Tile stem (cons. first (cons. second nil.))),
  backward : Id Word (append Tile v u)
               (append Tile stem (cons. second (cons. first nil.))) )

def near_commute (n : Nat)
  : NearCommute (generation n) (generation (suc. n))
  ≔ match n [
| zero. ↦ (
    stem ≔ cons. long. nil.,
    first ≔ long.,
    second ≔ short.,
    apart ≔ no_long_eq_short,
    forward ≔ refl _,
    backward ≔ refl _)
| suc. n ↦
    let c ≔ near_commute n in
    let u ≔ generation n in
    let v ≔ generation (suc. n) in
    (stem ≔ append Tile v (c .stem),
     first ≔ c .second,
     second ≔ c .first,
     apart ≔ p ↦ c .apart (inv Tile (c .second) (c .first) p),
     forward ≔ calc
       append Tile v (generation (suc. (suc. n)))
       = append Tile v (append Tile v u)
           by ap (append Tile v) (generation_recurrence n)
       = append Tile v
           (append Tile (c .stem)
              (cons. (c .second) (cons. (c .first) nil.)))
           by ap (append Tile v) (c .backward)
       = append Tile (append Tile v (c .stem))
           (cons. (c .second) (cons. (c .first) nil.))
           by ← append_assoc Tile v (c .stem)
                  (cons. (c .second) (cons. (c .first) nil.)) ∎,
     backward ≔ calc
       append Tile (generation (suc. (suc. n))) v
       = append Tile (append Tile v u) v
           by ap (x ↦ append Tile x v) (generation_recurrence n)
       = append Tile v (append Tile u v)
           by append_assoc Tile v u v
       = append Tile v
           (append Tile (c .stem)
              (cons. (c .first) (cons. (c .second) nil.)))
           by ap (append Tile v) (c .forward)
       = append Tile (append Tile v (c .stem))
           (cons. (c .first) (cons. (c .second) nil.))
           by ← append_assoc Tile v (c .stem)
                  (cons. (c .first) (cons. (c .second) nil.)) ∎)]

{` The stems are palindromes. W (n + 2) = W (n + 1) W n is the stem s n
of near_commute n followed by two letters (generation_stem). So
s (n + 2) = W (n + 2) s (n + 1) splits around the two previous stems in
two ways, s (n + 2) = s (n + 1) x y s n and s (n + 2) = s n y x s (n + 1),
where x y are the letters after s (n + 1) in W (n + 3) (stem_split_right,
stem_split_left). Reversing the first, with s n and s (n + 1)
palindromes, gives the second, so every stem reads the same backwards
(stem_palindrome): L, LSL, LSLLSL, … These are the central words of the
theory of Sturmian words. `}
def generation_stem (n : Nat)
  : Id Word (generation (suc. (suc. n)))
      (append Tile (near_commute n .stem)
         (cons. (near_commute n .second)
            (cons. (near_commute n .first) nil.)))
  ≔ cat Word (generation (suc. (suc. n)))
      (append Tile (generation (suc. n)) (generation n))
      (append Tile (near_commute n .stem)
         (cons. (near_commute n .second)
            (cons. (near_commute n .first) nil.)))
      (generation_recurrence n) (near_commute n .backward)

def stem_split_right (n : Nat)
  : Id Word (near_commute (suc. (suc. n)) .stem)
      (append Tile (near_commute (suc. n) .stem)
         (cons. (near_commute (suc. n) .second)
            (cons. (near_commute (suc. n) .first) (near_commute n .stem))))
  ≔
  let x ≔ near_commute (suc. n) .second in
  let y ≔ near_commute (suc. n) .first in
  calc
    near_commute (suc. (suc. n)) .stem
    = append Tile
        (append Tile (generation (suc. (suc. n))) (generation (suc. n)))
        (near_commute n .stem)
        by ← append_assoc Tile (generation (suc. (suc. n)))
               (generation (suc. n)) (near_commute n .stem)
    = append Tile
        (append Tile (near_commute (suc. n) .stem) (cons. x (cons. y nil.)))
        (near_commute n .stem)
        by ap (w ↦ append Tile w (near_commute n .stem))
             (near_commute (suc. n) .backward)
    = append Tile (near_commute (suc. n) .stem)
        (cons. x (cons. y (near_commute n .stem)))
        by append_assoc Tile (near_commute (suc. n) .stem)
             (cons. x (cons. y nil.)) (near_commute n .stem) ∎

def stem_split_left (n : Nat)
  : Id Word (near_commute (suc. (suc. n)) .stem)
      (append Tile (near_commute n .stem)
         (cons. (near_commute n .second)
            (cons. (near_commute n .first) (near_commute (suc. n) .stem))))
  ≔
  let x ≔ near_commute n .second in
  let y ≔ near_commute n .first in
  calc
    near_commute (suc. (suc. n)) .stem
    = append Tile
        (append Tile (near_commute n .stem) (cons. x (cons. y nil.)))
        (near_commute (suc. n) .stem)
        by ap (w ↦ append Tile w (near_commute (suc. n) .stem))
             (generation_stem n)
    = append Tile (near_commute n .stem)
        (cons. x (cons. y (near_commute (suc. n) .stem)))
        by append_assoc Tile (near_commute n .stem)
             (cons. x (cons. y nil.)) (near_commute (suc. n) .stem) ∎

def stem_palindrome (n : Nat)
  : Id Word (reverse Tile (near_commute n .stem)) (near_commute n .stem)
  ≔ match n [
| zero. ↦ refl _
| suc. n ↦ match n [
  | zero. ↦ refl _
  | suc. n ↦
      let a ≔ near_commute n .stem in
      let b ≔ near_commute (suc. n) .stem in
      let x ≔ near_commute (suc. n) .second in
      let y ≔ near_commute (suc. n) .first in
      calc
        reverse Tile (near_commute (suc. (suc. n)) .stem)
        = reverse Tile
            (append Tile b (append Tile (cons. x (cons. y nil.)) a))
            by ap (reverse Tile) (stem_split_right n)
        = append Tile
            (reverse Tile (append Tile (cons. x (cons. y nil.)) a))
            (reverse Tile b)
            by reverse_append Tile b
                 (append Tile (cons. x (cons. y nil.)) a)
        = append Tile
            (append Tile (reverse Tile a) (cons. y (cons. x nil.)))
            (reverse Tile b)
            by ap (z ↦ append Tile z (reverse Tile b))
                 (reverse_append Tile (cons. x (cons. y nil.)) a)
        = append Tile (append Tile a (cons. y (cons. x nil.)))
            (reverse Tile b)
            by ap
                 (z ↦
                  append Tile (append Tile z (cons. y (cons. x nil.)))
                    (reverse Tile b)) (stem_palindrome n)
        = append Tile (append Tile a (cons. y (cons. x nil.))) b
            by ap (append Tile (append Tile a (cons. y (cons. x nil.))))
                 (stem_palindrome (suc. n))
        = append Tile a (cons. y (cons. x b))
            by append_assoc Tile a (cons. y (cons. x nil.)) b
        = near_commute (suc. (suc. n)) .stem
            by ← stem_split_left n ∎]]

{` A direct recogniser for the forbidden factor SS. `}
def has_ss (w : Word) : Bool ≔ match w [
| nil. ↦ false.
| cons. t v ↦ match t [
  | long. ↦ has_ss v
  | short. ↦ match v [
    | nil. ↦ false.
    | cons. t' v' ↦ match t' [ long. ↦ has_ss v' | short. ↦ true. ]]]]

{` Prove two properties simultaneously: the inflated word and that word
preceded by a short tile both avoid SS. The stronger induction
hypothesis lets the proof close without inspecting neighbouring words. `}
def SafeInflation (w : Word) : Type ≔ sig (
  plain : Id Bool (has_ss (inflate w)) false.,
  prefixed : Id Bool (has_ss (cons. short. (inflate w))) false. )

def safe_inflation (w : Word) : SafeInflation w ≔ match w [
| nil. ↦ (refl false., refl false.)
| cons. t v ↦ match t [
  | long. ↦ (safe_inflation v .prefixed, safe_inflation v .prefixed)
  | short. ↦ (safe_inflation v .plain, safe_inflation v .plain)]]

def no_ss_after_inflate (w : Word) : Id Bool (has_ss (inflate w)) false.
  ≔ safe_inflation w .plain

def no_ss_in_generation (n : Nat) : Id Bool (has_ss (generation n)) false.
  ≔ match n [
| zero. ↦ refl false.
| suc. k ↦ no_ss_after_inflate (generation k)]
