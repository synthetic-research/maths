{` The Fibonacci word is as simple as a word without an eventual period
can be, and the two-sided Fibonacci word, which has the same factors, is
as simple as a word without a period can be.

By the Morse–Hedlund theorem of lib/morse_hedlund.ny, a one-sided word
that is not eventually periodic has at least n + 1 factors of each
length n, and so has a two-sided word that is not periodic. The
Fibonacci word is not eventually periodic (aperiodicity.ny) and has
exactly n + 1 factors of each length n (complexity.ny): the list of
those factors contains every window of length n of the word, and no
list with fewer entries does (sturmian).

The two-sided Fibonacci word of model_set.ny is not periodic, so it too
has at least n + 1 factors of each length n (two_sided_fib_bound), and it
has exactly n + 1, those of the one-sided word (two_sided_sturmian). Its
right half is the one-sided word, so each window of that is a window of
the two-sided word (fib_window_two_sided). Conversely, around its centre
the two-sided word reads the first c letters of the one-sided word
backwards, then L S, then the word (two_sided_view). For odd n the stem
s of W n W (n + 1) in fibonacci.ny is a prefix of the word and a
palindrome, and W (n + 2) = s L S, so the block of length 2 |s| + 2
around the centre is W (n + 2) s (two_sided_block). That block occurs in
the one-sided word, inside W (n + 2) W (n + 2) in
W (n + 5) = W (n + 3) W (n + 2) W (n + 2) W (n + 1) (stem_block_factor).
The stems grow without bound, so every window of the two-sided word lies
in such a block, and occurs in the one-sided word
(two_sided_window_occurs). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/int"
import "fibonacci"
import "cut_and_project"
import "complexity"
import "aperiodicity"
import "recurrence"
import "model_set"
import "../../lib/morse_hedlund"

{` The Fibonacci word attains the bound. Its windows are the words that
the walk reads, the factors of complexity.ny, so the list of n + 1
distinct factors of length n from complexity contains them all, and by
the theorem no list with fewer entries does (sturmian). `}
def fib_window (k n : Nat) : Id Word (window Tile fib_word k n) (wread n k)
  ≔ match n [
| zero. ↦ nil.
| suc. n ↦
    cat Word (window Tile fib_word k (suc. n))
      (cons. (fib_word k) (wread n (suc. k))) (wread (suc. n) k)
      (cons. (refl (fib_word k)) (fib_window (suc. k) n))
      (inv Word (wread (suc. n) k) (cons. (fib_word k) (wread n (suc. k)))
         (walk_tile_cons n (walk_point k .fst) (walk_point k .snd)
            (fib_word k)))]

def fib_aperiodic (p N : Nat) (per : Periodic Tile fib_word (suc. p) N)
  : Empty
  ≔ not_eventually_periodic p N per

def fib_covered (n i : Nat)
  : Elem Word (window Tile fib_word i n) (words n (complexity n .factors))
  ≔ complexity n
      .complete (window Tile fib_word i n)
        (factor_rw (wread n i) (window Tile fib_word i n)
           (inv Word (window Tile fib_word i n) (wread n i)
              (fib_window i n)) (position_factor i n))
        (window_length Tile fib_word i n)

def sturmian (n : Nat)
  : Prod
      ((i : Nat)
       → Elem Word (window Tile fib_word i n)
           (words n (complexity n .factors)))
      (Prod
         (Id Nat (length Word (words n (complexity n .factors))) (suc. n))
         ((L : List Word) →
          ((i : Nat) → Elem Word (window Tile fib_word i n) L)
          → Le (suc. n) (length Word L)))
  ≔ (
  fib_covered n,
  (cat Nat (length Word (words n (complexity n .factors)))
     (length (Entry n) (complexity n .factors)) (suc. n)
     (length_map (Entry n) Word (entry_word n) (complexity n .factors))
     (complexity n .count),
   L cover ↦ morse_hedlund Tile tile_dec fib_word fib_aperiodic n L cover))

{` The two-sided Fibonacci word of model_set.ny is not periodic, so it
too has at least n + 1 factors of each length n. `}
def two_sided_fib_bound (n : Nat) (L : List Word)
  (cover : (t : Int) → Elem Word (window2 Tile two_sided_word t n) L)
  : Le (suc. n) (length Word L)
  ≔ morse_hedlund_two_sided Tile tile_dec two_sided_word
      two_sided_aperiodic n L cover

{` The two-sided word has the same factors as the one-sided word. Read
from −2 it is L S, then the word; read from −(c + 2), the first c letters
of the word backwards, then L S, then the word. `}
def two_sided_view_right (i d : Nat)
  : Id Word (window Tile (view Tile two_sided_word 2) (suc. (suc. i)) d)
      (window Tile fib_word i d)
  ≔ match d [
| zero. ↦ nil.
| suc. d ↦ cons. (refl (fib_word i)) (two_sided_view_right (suc. i) d)]

def two_sided_view (c d : Nat)
  : Id Word
      (window Tile (view Tile two_sided_word (suc. (suc. c))) zero.
         (nat_add d (suc. (suc. c))))
      (append Tile (reverse Tile (window Tile fib_word zero. c))
         (cons. long. (cons. short. (window Tile fib_word zero. d))))
  ≔ match c [
| zero. ↦
    cons. (refl long.) (cons. (refl short.) (two_sided_view_right zero. d))
| suc. c ↦
    let X : Word
      ≔ cons. long. (cons. short. (window Tile fib_word zero. d)) in
    let R ≔ reverse Tile (window Tile fib_word zero. c) in
    calc
      window Tile (view Tile two_sided_word (suc. (suc. (suc. c)))) zero.
        (nat_add d (suc. (suc. (suc. c))))
      = cons. (fib_word c) (append Tile R X)
          by cons. (refl (fib_word c))
               (cat Word
                  (window Tile
                     (view Tile two_sided_word (suc. (suc. (suc. c)))) 1
                     (nat_add d (suc. (suc. c))))
                  (window Tile (view Tile two_sided_word (suc. (suc. c)))
                     zero. (nat_add d (suc. (suc. c)))) (append Tile R X)
                  (window_shift Tile two_sided_word (suc. (suc. c)) 1 zero.
                     (nat_add d (suc. (suc. c)))) (two_sided_view c d))
      = cons. (fib_word (nat_add zero. c)) (append Tile R X)
          by ← cons. (ap fib_word (nat_add_zero_left c))
                 (refl (append Tile R X))
      = append Tile
          (reverse Tile
             (snoc Tile (window Tile fib_word zero. c)
                (fib_word (nat_add zero. c)))) X
          by ← ap (y ↦ append Tile y X)
                 (reverse_snoc Tile (window Tile fib_word zero. c)
                    (fib_word (nat_add zero. c)))
      = append Tile (reverse Tile (window Tile fib_word zero. (suc. c))) X
          by ← ap (y ↦ append Tile (reverse Tile y) X)
                 (window_snoc Tile fib_word zero. c) ∎]

{` For odd n the two letters after the stem in W (n + 2) are L S, and the
stems for the odd indices are as long as needed. `}
def odd_num (j : Nat) : Nat ≔ match j [
| zero. ↦ 1
| suc. j ↦ suc. (suc. (odd_num j))]

def odd_second (j : Nat) : Id Tile (near_commute (odd_num j) .second) long.
  ≔ match j [ zero. ↦ refl long. | suc. j ↦ odd_second j ]

def odd_first (j : Nat) : Id Tile (near_commute (odd_num j) .first) short.
  ≔ match j [ zero. ↦ refl short. | suc. j ↦ odd_first j ]

def le_odd_num (j : Nat) : Le j (odd_num j) ≔ match j [
| zero. ↦ ()
| suc. j ↦
    le_trans j (odd_num j) (suc. (odd_num j)) (le_odd_num j)
      (le_suc (odd_num j))]

{` A word that the walk reads from the origin is the prefix of the
Fibonacci word of its length (fib_prefix), and a factor is one of its
windows (fib_occurrence). In particular each stem is a prefix. `}
def fib_prefix (u : Word) (g : Legal zero. zero. u)
  : Id Word (window Tile fib_word zero. (length Tile u)) u
  ≔ cat Word (window Tile fib_word zero. (length Tile u))
      (wread (length Tile u) zero.) u (fib_window zero. (length Tile u))
      (legal_walk u zero. zero. g)

def fib_occurrence (u : Word) (h : IsFactor u)
  : Pair Nat (k ↦ Id Word (window Tile fib_word k (length Tile u)) u)
  ≔
  let p ≔ factor_position u h in
  (p .fst,
   cat Word (window Tile fib_word (p .fst) (length Tile u))
     (wread (length Tile u) (p .fst)) u
     (fib_window (p .fst) (length Tile u)) (p .snd))

def stem_prefix (n : Nat)
  : Id Word
      (window Tile fib_word zero. (length Tile (near_commute n .stem)))
      (near_commute n .stem)
  ≔
  let T : Word
    ≔ cons. (near_commute n .second) (cons. (near_commute n .first) nil.)
    in
  fib_prefix (near_commute n .stem)
    (legal_prefix (near_commute n .stem) T zero. zero.
       (tr Word (Legal zero. zero.) (generation (suc. (suc. n)))
          (append Tile (near_commute n .stem) T) (generation_stem n)
          (generation_legal (suc. (suc. n)))))

{` W (n + 2) followed by the stem s n is a factor: W (n + 5) is
W (n + 3) W (n + 2) W (n + 2) W (n + 1), and s n is a prefix of
W (n + 2). `}
def stem_block_factor (n : Nat)
  : IsFactor
      (append Tile (generation (suc. (suc. n))) (near_commute n .stem))
  ≔
  let W1 ≔ generation (suc. n) in
  let W2 ≔ generation (suc. (suc. n)) in
  let W3 ≔ generation (suc. (suc. (suc. n))) in
  let S ≔ near_commute n .stem in
  let T : Word
    ≔ cons. (near_commute n .second) (cons. (near_commute n .first) nil.)
    in
  let e
    : Id Word (generation (suc. (suc. (suc. (suc. (suc. n))))))
        (append Tile W3 (append Tile (append Tile W2 S) (append Tile T W1)))
    ≔ calc
    generation (suc. (suc. (suc. (suc. (suc. n)))))
    = append Tile (generation (suc. (suc. (suc. (suc. n))))) W3
        by generation_recurrence (suc. (suc. (suc. n)))
    = append Tile (append Tile W3 W2) (append Tile W2 W1)
        by refl (append Tile) (generation_recurrence (suc. (suc. n)))
             (generation_recurrence (suc. n))
    = append Tile W3 (append Tile W2 (append Tile W2 W1))
        by append_assoc Tile W3 W2 (append Tile W2 W1)
    = append Tile W3 (append Tile W2 (append Tile (append Tile S T) W1))
        by ap (z ↦ append Tile W3 (append Tile W2 (append Tile z W1)))
             (generation_stem n)
    = append Tile W3 (append Tile W2 (append Tile S (append Tile T W1)))
        by ap (z ↦ append Tile W3 (append Tile W2 z))
             (append_assoc Tile S T W1)
    = append Tile W3 (append Tile (append Tile W2 S) (append Tile T W1))
        by ← ap (append Tile W3)
               (append_assoc Tile W2 S (append Tile T W1)) ∎ in
  factor_prefix (append Tile W2 S) (append Tile T W1)
    (factor_suffix W3 (append Tile (append Tile W2 S) (append Tile T W1))
       (factor_rw (generation (suc. (suc. (suc. (suc. (suc. n))))))
          (append Tile W3
             (append Tile (append Tile W2 S) (append Tile T W1))) e
          (gen_factor (suc. (suc. (suc. (suc. (suc. n))))))))

{` For odd n, with s the stem and C its length, the 2 C + 2 letters of the
two-sided word from −(C + 2) are s reversed, L S, s, which is W (n + 2) s,
so they are a window of the one-sided word. `}
def two_sided_block (j : Nat)
  : Pair Nat
      (k ↦
       Id Word
         (window Tile
            (view Tile two_sided_word
               (suc. (suc. (length Tile (near_commute (odd_num j) .stem)))))
            zero.
            (nat_add (length Tile (near_commute (odd_num j) .stem))
               (suc. (suc. (length Tile (near_commute (odd_num j) .stem))))))
         (window Tile fib_word k
            (nat_add (length Tile (near_commute (odd_num j) .stem))
               (suc. (suc. (length Tile (near_commute (odd_num j) .stem)))))))
  ≔
  let n ≔ odd_num j in
  let S ≔ near_commute n .stem in
  let C ≔ length Tile S in
  let K : Nat ≔ suc. (suc. C) in
  let W ≔ generation (suc. (suc. n)) in
  let LS : Word ≔ cons. long. (cons. short. nil.) in
  let eT
    : Id Word
        (cons. (near_commute n .second)
           (cons. (near_commute n .first) nil.)) LS
    ≔ cons. (odd_second j) (cons. (odd_first j) nil.) in
  let eW : Id Word W (append Tile S LS)
    ≔ cat Word W
        (append Tile S
           (cons. (near_commute n .second)
              (cons. (near_commute n .first) nil.))) (append Tile S LS)
        (generation_stem n) (ap (append Tile S) eT) in
  let o ≔ fib_occurrence (append Tile W S) (stem_block_factor n) in
  let eM : Id Nat (length Tile (append Tile W S)) (nat_add C K) ≔ calc
    length Tile (append Tile W S)
    = nat_add (length Tile W) C
        by length_append Tile W S
    = nat_add (length Tile (append Tile S LS)) C
        by ap (z ↦ nat_add (length Tile z) C) eW
    = nat_add K C
        by ap (z ↦ nat_add z C) (length_append Tile S LS)
    = nat_add C K
        by nat_add_comm K C ∎ in
  (o .fst,
   calc
     window Tile (view Tile two_sided_word K) zero. (nat_add C K)
     = append Tile (reverse Tile (window Tile fib_word zero. C))
         (cons. long. (cons. short. (window Tile fib_word zero. C)))
         by two_sided_view C C
     = append Tile (reverse Tile S) (cons. long. (cons. short. S))
         by ap
              (z ↦
               append Tile (reverse Tile z) (cons. long. (cons. short. z)))
              (stem_prefix n)
     = append Tile S (cons. long. (cons. short. S))
         by ap (z ↦ append Tile z (cons. long. (cons. short. S)))
              (stem_palindrome n)
     = append Tile (append Tile S LS) S
         by ← append_assoc Tile S LS S
     = append Tile W S
         by ← ap (z ↦ append Tile z S) eW
     = window Tile fib_word (o .fst) (length Tile (append Tile W S))
         by ← o .snd
     = window Tile fib_word (o .fst) (nat_add C K)
         by ap (window Tile fib_word (o .fst)) eM ∎)

{` Every window of the two-sided word is a window of the one-sided word,
and conversely. A window at t ≥ 0 lies in the right half, which is the
one-sided word. A window of length m at −(b + 1) lies in the block
around the centre once the stem has at least b + m letters. `}
def two_sided_window_pos (a m : Nat)
  : Id Word (window2 Tile two_sided_word (pos. a) m)
      (window Tile fib_word a m)
  ≔ match m [
| zero. ↦ nil.
| suc. m ↦ cons. (refl (fib_word a)) (two_sided_window_pos (suc. a) m)]

def two_sided_window_occurs (t : Int) (m : Nat)
  : Pair Nat
      (k ↦
       Id Word (window2 Tile two_sided_word t m) (window Tile fib_word k m))
  ≔ match t [
| pos. a ↦ (a, two_sided_window_pos a m)
| negsuc. b ↦
    let j ≔ nat_add b m in
    let n ≔ odd_num j in
    let C ≔ length Tile (near_commute n .stem) in
    let K : Nat ≔ suc. (suc. C) in
    let big : Le j C ≔ le_trans j n C (le_odd_num j) (stem_long n) in
    let le_b : Le b C
      ≔ le_trans b j C (le_add_right b b m (le_refl b)) big in
    let le_m : Le m C ≔ le_trans m j C (le_add_left b m) big in
    let d ≔ nat_sub K (suc. b) in
    let ed : Id Nat (nat_add d (suc. b)) K
      ≔ sub_add_from_le K (suc. b) (le_trans b C (suc. C) le_b (le_suc C))
      in
    let eK : Id Nat (nat_add (suc. b) d) K
      ≔ cat Nat (nat_add (suc. b) d) (nat_add d (suc. b)) K
          (nat_add_comm (suc. b) d) ed in
    let le_d : Le d K
      ≔ tr Nat (Le d) (nat_add d (suc. b)) K ed
          (le_add_right d d (suc. b) (le_refl d)) in
    let B ≔ two_sided_block j in
    (nat_add (B .fst) d,
     calc
       window2 Tile two_sided_word (negsuc. b) m
       = window Tile (view Tile two_sided_word (suc. b)) zero. m
           by ← window_view Tile two_sided_word (suc. b) zero. m
       = window Tile (view Tile two_sided_word (nat_add (suc. b) d))
           (nat_add zero. d) m
           by ← window_shift Tile two_sided_word (suc. b) d zero. m
       = window Tile (view Tile two_sided_word K) (nat_add zero. d) m
           by ap
                (z ↦
                 window Tile (view Tile two_sided_word z) (nat_add zero. d)
                   m) eK
       = window Tile fib_word (nat_add (B .fst) d) m
           by window_sub Tile (view Tile two_sided_word K) fib_word zero.
                (B .fst) (nat_add C K) (B .snd) d m
                (tr Nat (Le (nat_add d m)) (nat_add K C) (nat_add C K)
                   (nat_add_comm K C) (add_le_add d K m C le_d le_m)) ∎)]

def fib_window_two_sided (k m : Nat)
  : Id Word (window Tile fib_word k m)
      (window2 Tile two_sided_word (pos. k) m)
  ≔ inv Word (window2 Tile two_sided_word (pos. k) m)
      (window Tile fib_word k m) (two_sided_window_pos k m)

{` So the two-sided word has exactly n + 1 factors of each length n: the
list of complexity.ny contains its windows of length n, each entry is one
of them, and by the theorem no shorter list contains them all. `}
def two_sided_covered (n : Nat) (t : Int)
  : Elem Word (window2 Tile two_sided_word t n)
      (words n (complexity n .factors))
  ≔
  let o ≔ two_sided_window_occurs t n in
  tr Word (y ↦ Elem Word y (words n (complexity n .factors)))
    (window Tile fib_word (o .fst) n) (window2 Tile two_sided_word t n)
    (inv Word (window2 Tile two_sided_word t n)
       (window Tile fib_word (o .fst) n) (o .snd)) (fib_covered n (o .fst))

def entry_two_sided (n : Nat) (e : Entry n)
  : Pair Int
      (t ↦ Id Word (window2 Tile two_sided_word t n) (entry_word n e))
  ≔
  let o ≔ fib_occurrence (e .word) (e .occ) in
  (pos. (o .fst),
   calc
     window2 Tile two_sided_word (pos. (o .fst)) n
     = window Tile fib_word (o .fst) n
         by two_sided_window_pos (o .fst) n
     = window Tile fib_word (o .fst) (length Tile (e .word))
         by ← ap (window Tile fib_word (o .fst)) (e .len)
     = e .word
         by o .snd ∎)

def two_sided_sturmian (n : Nat)
  : Prod
      ((t : Int)
       → Elem Word (window2 Tile two_sided_word t n)
           (words n (complexity n .factors)))
      (Prod
         (Id Nat (length Word (words n (complexity n .factors))) (suc. n))
         ((L : List Word) →
          ((t : Int) → Elem Word (window2 Tile two_sided_word t n) L)
          → Le (suc. n) (length Word L)))
  ≔ (two_sided_covered n, (sturmian n .snd .fst, two_sided_fib_bound n))

{` Computations: the five letters of the two-sided word from −5, the
positions in the one-sided word of the blocks for the two shortest
stems, of 8 and 24 letters, and that of a window of length one at −1. `}
def two_sided_window_example
  : Id Word (window2 Tile two_sided_word (negsuc. 4) 5)
      (cons. long.
         (cons. short. (cons. long. (cons. long. (cons. short. nil.)))))
  ≔ refl _

def two_sided_block_zero : Id Nat (two_sided_block 0 .fst) 8 ≔ refl _

def two_sided_block_one : Id Nat (two_sided_block 1 .fst) 21 ≔ refl _

def two_sided_occurrence_example
  : Id Nat (two_sided_window_occurs (negsuc. 0) 1 .fst) 33
  ≔ refl _
