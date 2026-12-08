{` The Fibonacci word has exactly n + 1 factors of each length n.

A factor is a word that the walk reads from a point of the strip
(IsFactor). The points of the strip are exactly the points of the walk,
so the factors are the words that occur in the infinite Fibonacci word
(factor_position, position_factor).

Balance. If u and v are factors of the same length, v has at most one
long tile more than u (factor_balance). The walk reads u from a point P
of the strip to P + (a, b), where a and b count its long and short
tiles. Both points lie in the strip, so a − b φ lies strictly between
−1 − φ and 1 + φ (disp_upper, disp_lower). If v, with counts (a', b'),
had a' ≥ a + 2, then b ≥ b' + 2, and
(a' − b' φ) − (a − b φ) = (a' − a) + (b − b') φ ≥ 2 + 2 φ, which the bounds
forbid. In particular SS is not a factor, since LL is (no_ss).

Special factors. A factor u is right special when uL and uS are both
factors. Two right special factors of the same length are equal
(rs_unique). Suffixes of right special factors are right special, so by
induction the two factors are x w and y w; if x ≠ y, then LwL and SwS
are both factors, and their numbers of long tiles differ by two, against
balance. There is a right special factor of every length
(right_special). W n W (n + 1) and W (n + 1) W n are both factors, and
they differ only in their last two letters (near_commute). So their
common stem, followed by either letter, is a factor: the stem is right
special, and so is each of its suffixes.

Counting. A factor of length n + 1 is a factor of length n followed by a
letter. A factor of length n other than the right special one r has
exactly one such letter, the letter after any of its occurrences; r has
two. So a list of the n + 1 factors of length n gives the n + 2 factors
of length n + 1: rL, then each factor of length n followed by its letter,
or by S in the case of r. By induction (complexity), for every n there
is a list of factors of length n with n + 1 entries, without repetition,
that contains every factor of length n: p (n) = n + 1. For length 2 the
list is LL, LS, SL (factors_two). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"

{` Factors: words read by the walk from a point of the strip. `}
def IsFactor (u : Word) : Type ≔ sig (
  l : Nat,
  s : Nat,
  strip : Strip l s,
  legal : Legal l s u )

{` Rewriting the word of a factor along an identification keeps its
point, so that the point still computes. `}
def factor_rw (u u' : Word) (p : Id Word u u') (h : IsFactor u)
  : IsFactor u'
  ≔ (
  l ≔ h .l,
  s ≔ h .s,
  strip ≔ h .strip,
  legal ≔ tr Word (Legal (h .l) (h .s)) u u' p (h .legal))

{` The point the walk reaches after reading a word. `}
def walk_end (l s : Nat) (u : Word) : Prod Nat Nat ≔ match u [
| nil. ↦ (l, s)
| cons. t v ↦ match t [
  | long. ↦ walk_end (suc. l) s v
  | short. ↦ walk_end l (suc. s) v]]

def walk_end_counts (u : Word) (l s : Nat)
  : Id (Prod Nat Nat) (walk_end l s u)
      (nat_add l (long_count u), nat_add s (short_count u))
  ≔ match u [
| nil. ↦ (refl l, refl s)
| cons. t v ↦ match t [
  | long. ↦
      cat (Prod Nat Nat) (walk_end (suc. l) s v)
        (nat_add (suc. l) (long_count v), nat_add s (short_count v))
        (suc. (nat_add l (long_count v)), nat_add s (short_count v))
        (walk_end_counts v (suc. l) s)
        (nat_add_suc_left l (long_count v),
         refl (nat_add s (short_count v)))
  | short. ↦
      cat (Prod Nat Nat) (walk_end l (suc. s) v)
        (nat_add l (long_count v), nat_add (suc. s) (short_count v))
        (nat_add l (long_count v), suc. (nat_add s (short_count v)))
        (walk_end_counts v l (suc. s))
        (refl (nat_add l (long_count v)),
         nat_add_suc_left s (short_count v))]]

def legal_end_strip (u : Word) (l s : Nat) (h : Strip l s)
  (g : Legal l s u)
  : Strip (walk_end l s u .fst) (walk_end l s u .snd)
  ≔ match u [
| nil. ↦ h
| cons. t v ↦ match t [
  | long. ↦
      legal_end_strip v (suc. l) s (long_step_in_strip l s h (g .fst))
        (g .snd)
  | short. ↦
      legal_end_strip v l (suc. s) (short_step_in_strip l s h (g .fst))
        (g .snd)]]

def end_strip (u : Word) (h : IsFactor u)
  : Strip (nat_add (h .l) (long_count u)) (nat_add (h .s) (short_count u))
  ≔ tr (Prod Nat Nat) (P ↦ Strip (P .fst) (P .snd))
      (walk_end (h .l) (h .s) u)
      (nat_add (h .l) (long_count u), nat_add (h .s) (short_count u))
      (walk_end_counts u (h .l) (h .s))
      (legal_end_strip u (h .l) (h .s) (h .strip) (h .legal))

{` Factors are closed under suffixes and prefixes. `}
def factor_tail (x : Tile) (u : Word) (h : IsFactor (cons. x u))
  : IsFactor u
  ≔ match x [
| long. ↦ (
    l ≔ suc. (h .l),
    s ≔ h .s,
    strip ≔ long_step_in_strip (h .l) (h .s) (h .strip) (h .legal .fst),
    legal ≔ h .legal .snd)
| short. ↦ (
    l ≔ h .l,
    s ≔ suc. (h .s),
    strip ≔ short_step_in_strip (h .l) (h .s) (h .strip) (h .legal .fst),
    legal ≔ h .legal .snd)]

def factor_suffix (u v : Word) (h : IsFactor (append Tile u v))
  : IsFactor v
  ≔ match u [
| nil. ↦ h
| cons. x u ↦ factor_suffix u v (factor_tail x (append Tile u v) h)]

def legal_prefix (u v : Word) (l s : Nat) (g : Legal l s (append Tile u v))
  : Legal l s u
  ≔ match u [
| nil. ↦ ()
| cons. t w ↦ match t [
  | long. ↦ (g .fst, legal_prefix w v (suc. l) s (g .snd))
  | short. ↦ (g .fst, legal_prefix w v l (suc. s) (g .snd))]]

def factor_prefix (u v : Word) (h : IsFactor (append Tile u v))
  : IsFactor u
  ≔ (
  l ≔ h .l,
  s ≔ h .s,
  strip ≔ h .strip,
  legal ≔ legal_prefix u v (h .l) (h .s) (h .legal))

{` A factor followed by the letter after one of its occurrences is a
factor. `}
def legal_single (l s : Nat) (t : Tile) (e : Id Tile (next_tile l s) t)
  : Legal l s (cons. t nil.)
  ≔ match t [ long. ↦ (e, ()) | short. ↦ (e, ()) ]

def legal_snoc_next (u : Word) (l s : Nat) (g : Legal l s u)
  : Legal l s
      (snoc Tile u (next_tile (walk_end l s u .fst) (walk_end l s u .snd)))
  ≔ match u [
| nil. ↦ legal_single l s (next_tile l s) (refl (next_tile l s))
| cons. t w ↦ match t [
  | long. ↦ (g .fst, legal_snoc_next w (suc. l) s (g .snd))
  | short. ↦ (g .fst, legal_snoc_next w l (suc. s) (g .snd))]]

def next_after (u : Word) (h : IsFactor u) : Tile
  ≔ next_tile (walk_end (h .l) (h .s) u .fst)
      (walk_end (h .l) (h .s) u .snd)

def factor_snoc_next (u : Word) (h : IsFactor u)
  : IsFactor (snoc Tile u (next_after u h))
  ≔ (
  l ≔ h .l,
  s ≔ h .s,
  strip ≔ h .strip,
  legal ≔ legal_snoc_next u (h .l) (h .s) (h .legal))

{` Factors are the words that occur in the infinite word. `}
def walk_legal (k l s : Nat) : Legal l s (walk_word k l s) ≔ match k [
| zero. ↦ ()
| suc. k ↦ walk_tile_legal k l s (next_tile l s) (refl (next_tile l s))]

and walk_tile_legal (k l s : Nat) (t : Tile)
  (e : Id Tile (next_tile l s) t)
  : Legal l s (walk_tile k l s t)
  ≔ match t [
| long. ↦ (e, walk_legal k (suc. l) s)
| short. ↦ (e, walk_legal k l (suc. s))]

def position_factor (k n : Nat)
  : IsFactor (walk_word n (walk_point k .fst) (walk_point k .snd))
  ≔ (
  l ≔ walk_point k .fst,
  s ≔ walk_point k .snd,
  strip ≔ walk_point_strip k,
  legal ≔ walk_legal n (walk_point k .fst) (walk_point k .snd))

def factor_position (u : Word) (h : IsFactor u)
  : Pair Nat
      (k ↦
       Id Word
         (walk_word (length Tile u) (walk_point k .fst) (walk_point k .snd))
         u)
  ≔ (
  nat_add (h .l) (h .s),
  tr (Prod Nat Nat)
    (P ↦ Id Word (walk_word (length Tile u) (P .fst) (P .snd)) u)
    (h .l, h .s) (walk_point (nat_add (h .l) (h .s)))
    (strip_on_walk (h .l) (h .s) (h .strip))
    (legal_walk u (h .l) (h .s) (h .legal)))

{` Balance. A segment of the walk between two points of the strip, with
a long and b short tiles, has a < 1 + (b + 1) φ and b φ < a + 1 + φ. `}
def disp_upper (l s a b : Nat) (p : Strip l s)
  (q : Strip (nat_add l a) (nat_add s b))
  : PhiLt (a, zero.) (1, suc. b)
  ≔ phi_lt_cancel_left (a, zero.) (1, suc. b) (l, s)
      (phi_lt_rw (nat_add (nat_add l a) zero., nat_add zero. s)
         (nat_add l a, s)
         (nat_add zero. (suc. l), nat_add (suc. (nat_add s b)) zero.)
         (suc. l, suc. (nat_add s b))
         (refl (nat_add l a), nat_add_zero_left s)
         (nat_add_zero_left (suc. l), suc. (refl (nat_add s b)))
         (phi_lt_add (nat_add l a, zero.) (zero., suc. (nat_add s b))
            (zero., s) (suc. l, zero.) (q .snd)
            (phi_lt_weaken (zero., s) (suc. l, zero.) (p .fst))))

def disp_lower (l s a b : Nat) (p : Strip l s)
  (q : Strip (nat_add l a) (nat_add s b))
  : PhiLt (zero., b) (suc. a, 1)
  ≔ phi_lt_cancel_left (zero., b) (suc. a, 1) (l, s)
      (phi_lt_rw (nat_add zero. l, nat_add (nat_add s b) zero.)
         (l, nat_add s b)
         (nat_add (suc. (nat_add l a)) zero., nat_add zero. (suc. s))
         (suc. (nat_add l a), suc. s)
         (nat_add_zero_left l, refl (nat_add s b))
         (suc. (refl (nat_add l a)), nat_add_zero_left (suc. s))
         (phi_lt_add (zero., nat_add s b) (suc. (nat_add l a), zero.)
            (l, zero.) (zero., suc. s) (q .fst)
            (phi_lt_weaken (l, zero.) (zero., suc. s) (p .snd))))

def one_add (n : Nat) : Id Nat (nat_add 1 n) (suc. n)
  ≔ cat Nat (nat_add 1 n) (suc. (nat_add zero. n)) (suc. n)
      (nat_add_suc_left zero. n) (suc. (nat_add_zero_left n))

{` If a + b = a' + b' and a + k ≤ a' then b' + k ≤ b. `}
def le_swap_sum (a b a' b' k : Nat)
  (len : Id Nat (nat_add a b) (nat_add a' b')) (big : Le (nat_add a k) a')
  : Le (nat_add b' k) b
  ≔ le_from_add_le_add_right a (nat_add b' k) b
      (le_from_id_upper (nat_add (nat_add b' k) a) (nat_add a' b')
         (nat_add b a)
         (cat Nat (nat_add a' b') (nat_add a b) (nat_add b a)
            (inv Nat (nat_add a b) (nat_add a' b') len) (nat_add_comm a b))
         (le_from_id (nat_add (nat_add a k) b') (nat_add (nat_add b' k) a)
            (nat_add a' b')
            (calc
               nat_add (nat_add a k) b'
               = nat_add b' (nat_add a k)
                   by nat_add_comm (nat_add a k) b'
               = nat_add b' (nat_add k a)
                   by ap (nat_add b') (nat_add_comm a k)
               = nat_add (nat_add b' k) a
                   by ← nat_add_assoc b' k a ∎)
            (add_le_add_right (nat_add a k) a' b' big)))

def balance_core (a b a' b' : Nat) (up : PhiLt (a', zero.) (1, suc. b'))
  (low : PhiLt (zero., b) (suc. a, 1))
  (len : Id Nat (nat_add a b) (nat_add a' b'))
  : Le a' (suc. a)
  ≔ match le_dec a' (suc. a) [
| inl. h ↦ h
| inr. n ↦
    let big : Le (suc. (suc. a)) a' ≔ lt_from_not_le a' (suc. a) n in
    absurd (Le a' (suc. a))
      (phi_lt_le_absurd (a', nat_add zero. b)
         (suc. (nat_add 1 a), suc. (suc. b'))
         (phi_lt_add (a', zero.) (1, suc. b') (zero., b) (suc. a, 1) up
            (phi_lt_weaken (zero., b) (suc. a, 1) low))
         (phi_le_of_cle (suc. (nat_add 1 a), suc. (suc. b'))
            (a', nat_add zero. b)
            (le_from_id (suc. (suc. a)) (suc. (nat_add 1 a)) a'
               (suc. (inv Nat (nat_add 1 a) (suc. a) (one_add a))) big,
             le_from_id_upper (suc. (suc. b')) b (nat_add zero. b)
               (inv Nat (nat_add zero. b) b (nat_add_zero_left b))
               (le_swap_sum a b a' b' 2 len big))))]

def factor_balance (u v : Word) (hu : IsFactor u) (hv : IsFactor v)
  (len : Id Nat (length Tile u) (length Tile v))
  : Le (long_count v) (suc. (long_count u))
  ≔ balance_core (long_count u) (short_count u) (long_count v)
      (short_count v)
      (disp_upper (hv .l) (hv .s) (long_count v) (short_count v)
         (hv .strip) (end_strip v hv))
      (disp_lower (hu .l) (hu .s) (long_count u) (short_count u)
         (hu .strip) (end_strip u hu))
      (calc
         nat_add (long_count u) (short_count u)
         = length Tile u
             by ← length_from_counts u
         = length Tile v
             by len
         = nat_add (long_count v) (short_count v)
             by length_from_counts v ∎)

{` SS is not a factor: LL is, at position 2. `}
def no_ss (h : IsFactor (cons. short. (cons. short. nil.))) : Empty
  ≔ factor_balance (cons. short. (cons. short. nil.))
      (cons. long. (cons. long. nil.)) h (position_factor 2 2)
      (suc. (suc. zero.))

{` Right special factors. `}
def RightSpecial (u : Word) : Type ≔ sig (
  long_ext : IsFactor (snoc Tile u long.),
  short_ext : IsFactor (snoc Tile u short.) )

def rs_rw (u u' : Word) (p : Id Word u u') (h : RightSpecial u)
  : RightSpecial u'
  ≔ (
  long_ext ≔
    factor_rw (snoc Tile u long.) (snoc Tile u' long.)
      (ap (w ↦ snoc Tile w long.) p) (h .long_ext),
  short_ext ≔
    factor_rw (snoc Tile u short.) (snoc Tile u' short.)
      (ap (w ↦ snoc Tile w short.) p) (h .short_ext))

def rs_tail (x : Tile) (u : Word) (h : RightSpecial (cons. x u))
  : RightSpecial u
  ≔ (
  long_ext ≔ factor_tail x (snoc Tile u long.) (h .long_ext),
  short_ext ≔ factor_tail x (snoc Tile u short.) (h .short_ext))

def rs_suffix (p v : Word) (h : RightSpecial (append Tile p v))
  : RightSpecial v
  ≔ match p [
| nil. ↦ h
| cons. x p ↦ rs_suffix p v (rs_tail x (append Tile p v) h)]

def rs_of_two (u : Word) (x y : Tile) (apart : Not (Id Tile x y))
  (hx : IsFactor (snoc Tile u x)) (hy : IsFactor (snoc Tile u y))
  : RightSpecial u
  ≔ match x, y [
| long., long. ↦ absurd (RightSpecial u) (apart (refl long.))
| long., short. ↦ (long_ext ≔ hx, short_ext ≔ hy)
| short., long. ↦ (long_ext ≔ hy, short_ext ≔ hx)
| short., short. ↦ absurd (RightSpecial u) (apart (refl short.))]

def long_count_snoc_long (w : Word)
  : Id Nat (long_count (snoc Tile w long.)) (suc. (long_count w))
  ≔ match w [
| nil. ↦ suc. zero.
| cons. t w ↦ match t [
  | long. ↦ suc. (long_count_snoc_long w)
  | short. ↦ long_count_snoc_long w]]

def long_count_snoc_short (w : Word)
  : Id Nat (long_count (snoc Tile w short.)) (long_count w)
  ≔ match w [
| nil. ↦ zero.
| cons. t w ↦ match t [
  | long. ↦ suc. (long_count_snoc_short w)
  | short. ↦ long_count_snoc_short w]]

def length_snoc_swap (w : Word) (t t' : Tile)
  : Id Nat (length Tile (snoc Tile w t)) (length Tile (snoc Tile w t'))
  ≔ match w [
| nil. ↦ suc. zero.
| cons. _ w ↦ suc. (length_snoc_swap w t t')]

{` LwL and SwS are never both factors. `}
def unbalanced (w : Word) (hl : IsFactor (cons. long. (snoc Tile w long.)))
  (hs : IsFactor (cons. short. (snoc Tile w short.)))
  : Empty
  ≔ no_suc_le_self (long_count w)
      (le_from_id_upper (suc. (long_count w))
         (long_count (snoc Tile w short.)) (long_count w)
         (long_count_snoc_short w)
         (le_from_id (long_count (snoc Tile w long.)) (suc. (long_count w))
            (long_count (snoc Tile w short.)) (long_count_snoc_long w)
            (factor_balance (cons. short. (snoc Tile w short.))
               (cons. long. (snoc Tile w long.)) hs hl
               (suc. (length_snoc_swap w short. long.)))))

def rs_unique (u v : Word) (len : Id Nat (length Tile u) (length Tile v))
  (hu : RightSpecial u) (hv : RightSpecial v)
  : Id Word u v
  ≔ match u, v [
| nil., nil. ↦ nil.
| nil., cons. y v ↦
    absurd (Id Word nil. (cons. y v)) (no_zero_eq_suc (length Tile v) len)
| cons. x u, nil. ↦
    absurd (Id Word (cons. x u) nil.) (no_suc_eq_zero (length Tile u) len)
| cons. x u, cons. y v ↦
    let e : Id Word u v
      ≔ rs_unique u v (suc_injective (length Tile u) (length Tile v) len)
          (rs_tail x u hu) (rs_tail y v hv) in
    match x, y [
    | long., long. ↦ cons. (refl long.) e
    | short., short. ↦ cons. (refl short.) e
    | long., short. ↦
        absurd (Id Word (cons. long. u) (cons. short. v))
          (unbalanced u (hu .long_ext)
             (tr Word (w ↦ IsFactor (cons. short. (snoc Tile w short.))) v
                u (inv Word u v e) (hv .short_ext)))
    | short., long. ↦
        absurd (Id Word (cons. short. u) (cons. long. v))
          (unbalanced u
             (tr Word (w ↦ IsFactor (cons. long. (snoc Tile w long.))) v u
                (inv Word u v e) (hv .long_ext)) (hu .short_ext))]]

{` A right special factor of every length. `}
def gen_factor (n : Nat) : IsFactor (generation n) ≔ (
  l ≔ zero.,
  s ≔ zero.,
  strip ≔ origin_strip,
  legal ≔ generation_legal n)

def stem_special (n : Nat) : RightSpecial (near_commute n .stem) ≔
  let c ≔ near_commute n in
  let u ≔ generation n in
  let v ≔ generation (suc. n) in
  let back
    : IsFactor
        (append Tile (c .stem) (cons. (c .second) (cons. (c .first) nil.)))
    ≔ factor_rw (generation (suc. (suc. n)))
        (append Tile (c .stem) (cons. (c .second) (cons. (c .first) nil.)))
        (cat Word (generation (suc. (suc. n))) (append Tile v u)
           (append Tile (c .stem)
              (cons. (c .second) (cons. (c .first) nil.)))
           (generation_recurrence n) (c .backward))
        (gen_factor (suc. (suc. n))) in
  let three : IsFactor (append Tile v (append Tile u v))
    ≔ factor_rw (generation (suc. (suc. (suc. n))))
        (append Tile v (append Tile u v))
        (calc
           generation (suc. (suc. (suc. n)))
           = append Tile (generation (suc. (suc. n))) v
               by generation_recurrence (suc. n)
           = append Tile (append Tile v u) v
               by ap (x ↦ append Tile x v) (generation_recurrence n)
           = append Tile v (append Tile u v)
               by append_assoc Tile v u v ∎)
        (gen_factor (suc. (suc. (suc. n)))) in
  let forth
    : IsFactor
        (append Tile (c .stem) (cons. (c .first) (cons. (c .second) nil.)))
    ≔ factor_rw (append Tile u v)
        (append Tile (c .stem) (cons. (c .first) (cons. (c .second) nil.)))
        (c .forward) (factor_suffix v (append Tile u v) three) in
  rs_of_two (c .stem) (c .first) (c .second) (c .apart)
    (factor_prefix (snoc Tile (c .stem) (c .first))
       (cons. (c .second) nil.)
       (factor_rw
          (append Tile (c .stem)
             (cons. (c .first) (cons. (c .second) nil.)))
          (append Tile (snoc Tile (c .stem) (c .first))
             (cons. (c .second) nil.))
          (inv Word
             (append Tile (snoc Tile (c .stem) (c .first))
                (cons. (c .second) nil.))
             (append Tile (c .stem)
                (cons. (c .first) (cons. (c .second) nil.)))
             (append_assoc Tile (c .stem) (cons. (c .first) nil.)
                (cons. (c .second) nil.))) forth))
    (factor_prefix (snoc Tile (c .stem) (c .second))
       (cons. (c .first) nil.)
       (factor_rw
          (append Tile (c .stem)
             (cons. (c .second) (cons. (c .first) nil.)))
          (append Tile (snoc Tile (c .stem) (c .second))
             (cons. (c .first) nil.))
          (inv Word
             (append Tile (snoc Tile (c .stem) (c .second))
                (cons. (c .first) nil.))
             (append Tile (c .stem)
                (cons. (c .second) (cons. (c .first) nil.)))
             (append_assoc Tile (c .stem) (cons. (c .second) nil.)
                (cons. (c .first) nil.))) back))

{` The stem for W m W (m + 1) has at least m letters: its length plus 2
is fib (m + 2) + fib (m + 3). `}
def stem_long (m : Nat) : Le m (length Tile (near_commute m .stem)) ≔
  let c ≔ near_commute m in
  le_from_id_upper (suc. (suc. m))
    (nat_add (length Tile (generation m)) (fib (suc. (suc. (suc. m)))))
    (nat_add (length Tile (c .stem)) 2)
    (calc
       nat_add (length Tile (generation m)) (fib (suc. (suc. (suc. m))))
       = nat_add (length Tile (generation m))
           (length Tile (generation (suc. m)))
           by ap (nat_add (length Tile (generation m)))
                (inv Nat (length Tile (generation (suc. m)))
                   (fib (suc. (suc. (suc. m))))
                   (generation_length (suc. m)))
       = length Tile (append Tile (generation m) (generation (suc. m)))
           by ← length_append Tile (generation m) (generation (suc. m))
       = length Tile
           (append Tile (c .stem)
              (cons. (c .first) (cons. (c .second) nil.)))
           by ap (length Tile) (c .forward)
       = nat_add (length Tile (c .stem)) 2
           by length_append Tile (c .stem)
                (cons. (c .first) (cons. (c .second) nil.)) ∎)
    (le_trans (suc. (suc. m)) (fib (suc. (suc. (suc. m))))
       (nat_add (length Tile (generation m)) (fib (suc. (suc. (suc. m)))))
       (fib_gt (suc. m))
       (le_add_left (length Tile (generation m))
          (fib (suc. (suc. (suc. m))))))

{` The suffix of length m of a list with at least m entries. `}
def SuffixSplit (A : Type) (m : Nat) (u : List A) : Type ≔ sig (
  front : List A,
  back : List A,
  whole : Id (List A) u (append A front back),
  len : Id Nat (length A back) m )

def zero_of_le_zero (m : Nat) (h : Le m zero.) : Id Nat zero. m ≔ match m [
| zero. ↦ zero.
| suc. _ ↦ match h [ ]]

def split_suffix (A : Type) (m : Nat) (u : List A) (h : Le m (length A u))
  : SuffixSplit A m u
  ≔ match u [
| nil. ↦ (
    front ≔ nil.,
    back ≔ nil.,
    whole ≔ nil.,
    len ≔ zero_of_le_zero m h)
| cons. x u ↦ match le_dec m (length A u) [
  | inl. k ↦
      let r ≔ split_suffix A m u k in
      (front ≔ cons. x (r .front),
       back ≔ r .back,
       whole ≔ cons. (refl x) (r .whole),
       len ≔ r .len)
  | inr. k ↦ (
      front ≔ nil.,
      back ≔ cons. x u,
      whole ≔ cons. (refl x) (refl u),
      len ≔
        le_antisym (suc. (length A u)) m (lt_from_not_le m (length A u) k)
          h)]]

def SpecialFactor (m : Nat) : Type ≔ sig (
  word : Word,
  len : Id Nat (length Tile word) m,
  special : RightSpecial word )

def right_special (m : Nat) : SpecialFactor m ≔
  let c ≔ near_commute m in
  let r ≔ split_suffix Tile m (c .stem) (stem_long m) in
  (word ≔ r .back,
   len ≔ r .len,
   special ≔
     rs_suffix (r .front) (r .back)
       (rs_rw (c .stem) (append Tile (r .front) (r .back)) (r .whole)
          (stem_special m)))

{` Counting. An entry is a factor of length n with an occurrence. `}
def Entry (n : Nat) : Type ≔ sig (
  word : Word,
  len : Id Nat (length Tile word) n,
  occ : IsFactor word )

def entry_word (n : Nat) (e : Entry n) : Word ≔ e .word

def words (n : Nat) (F : List (Entry n)) : List Word
  ≔ list_map (Entry n) Word (entry_word n) F

def tile_dec (x y : Tile) : Sum (Id Tile x y) (Not (Id Tile x y))
  ≔ match x, y [
| long., long. ↦ inl. (refl long.)
| long., short. ↦ inr. no_long_eq_short
| short., long. ↦ inr. no_short_eq_long
| short., short. ↦ inl. (refl short.)]

def word_dec (u v : Word) : Sum (Id Word u v) (Not (Id Word u v))
  ≔ list_dec Tile tile_dec u v

{` The extension of an entry: S if it is the right special factor r,
otherwise the letter after its occurrence. `}
def ext_dec (n : Nat) (r : Word) (hr : RightSpecial r) (e : Entry n)
  (d : Sum (Id Word (e .word) r) (Not (Id Word (e .word) r)))
  : Entry (suc. n)
  ≔ match d [
| inl. q ↦ (
    word ≔ snoc Tile (e .word) short.,
    len ≔
      cat Nat (length Tile (snoc Tile (e .word) short.))
        (suc. (length Tile (e .word))) (suc. n)
        (length_snoc Tile (e .word) short.) (suc. (e .len)),
    occ ≔
      factor_rw (snoc Tile r short.) (snoc Tile (e .word) short.)
        (ap (w ↦ snoc Tile w short.) (inv Word (e .word) r q))
        (hr .short_ext))
| inr. _ ↦ (
    word ≔ snoc Tile (e .word) (next_after (e .word) (e .occ)),
    len ≔
      cat Nat
        (length Tile (snoc Tile (e .word) (next_after (e .word) (e .occ))))
        (suc. (length Tile (e .word))) (suc. n)
        (length_snoc Tile (e .word) (next_after (e .word) (e .occ)))
        (suc. (e .len)),
    occ ≔ factor_snoc_next (e .word) (e .occ))]

def ext (n : Nat) (r : Word) (hr : RightSpecial r) (e : Entry n)
  : Entry (suc. n)
  ≔ ext_dec n r hr e (word_dec (e .word) r)

def extra_entry (n : Nat) (r : Word) (hr : RightSpecial r)
  (rlen : Id Nat (length Tile r) n)
  : Entry (suc. n)
  ≔ (
  word ≔ snoc Tile r long.,
  len ≔
    cat Nat (length Tile (snoc Tile r long.)) (suc. (length Tile r))
      (suc. n) (length_snoc Tile r long.) (suc. rlen),
  occ ≔ hr .long_ext)

def next_factors (n : Nat) (r : Word) (hr : RightSpecial r)
  (rlen : Id Nat (length Tile r) n) (F : List (Entry n))
  : List (Entry (suc. n))
  ≔ cons. (extra_entry n r hr rlen)
      (list_map (Entry n) (Entry (suc. n)) (ext n r hr) F)

{` The new list has no repetition. `}
def ext_word (n : Nat) (r : Word) (hr : RightSpecial r) (e : Entry n)
  (d : Sum (Id Word (e .word) r) (Not (Id Word (e .word) r)))
  : Pair Tile
      (t ↦ Id Word (ext_dec n r hr e d .word) (snoc Tile (e .word) t))
  ≔ match d [
| inl. _ ↦ (short., refl (snoc Tile (e .word) short.))
| inr. _ ↦ (
    next_after (e .word) (e .occ),
    refl (snoc Tile (e .word) (next_after (e .word) (e .occ))))]

def ext_injective (n : Nat) (r : Word) (hr : RightSpecial r)
  (e e' : Entry n)
  (p : Id Word (entry_word (suc. n) (ext n r hr e))
         (entry_word (suc. n) (ext n r hr e')))
  : Id Word (entry_word n e) (entry_word n e')
  ≔
  let w ≔ ext_word n r hr e (word_dec (e .word) r) in
  let w' ≔ ext_word n r hr e' (word_dec (e' .word) r) in
  let q
    ≔ snoc_injective Tile (e .word) (e' .word) (w .fst) (w' .fst)
        (cat Word (snoc Tile (e .word) (w .fst)) (ext n r hr e .word)
           (snoc Tile (e' .word) (w' .fst))
           (inv Word (ext n r hr e .word) (snoc Tile (e .word) (w .fst))
              (w .snd))
           (cat Word (ext n r hr e .word) (ext n r hr e' .word)
              (snoc Tile (e' .word) (w' .fst)) p (w' .snd))) in
  q .fst

def nodup_ext (n : Nat) (r : Word) (hr : RightSpecial r)
  (F : List (Entry n)) (h : NoDup Word (words n F))
  : NoDup Word
      (words (suc. n) (list_map (Entry n) (Entry (suc. n)) (ext n r hr) F))
  ≔ tr (List Word) (NoDup Word)
      (list_map (Entry n) Word (x ↦ entry_word (suc. n) (ext n r hr x)) F)
      (words (suc. n) (list_map (Entry n) (Entry (suc. n)) (ext n r hr) F))
      (inv (List Word)
         (words (suc. n)
            (list_map (Entry n) (Entry (suc. n)) (ext n r hr) F))
         (list_map (Entry n) Word (x ↦ entry_word (suc. n) (ext n r hr x))
            F)
         (map_map (Entry n) (Entry (suc. n)) Word (ext n r hr)
            (entry_word (suc. n)) F))
      (nodup_map_reflect (Entry n) Word Word (entry_word n)
         (x ↦ entry_word (suc. n) (ext n r hr x)) (ext_injective n r hr) F
         h)

def ext_not_extra (n : Nat) (r : Word) (hr : RightSpecial r) (e : Entry n)
  (d : Sum (Id Word (e .word) r) (Not (Id Word (e .word) r)))
  (p : Id Word (snoc Tile r long.) (ext_dec n r hr e d .word))
  : Empty
  ≔ match d [
| inl. _ ↦
    no_long_eq_short (snoc_injective Tile r (e .word) long. short. p .snd)
| inr. q ↦
    q
      (inv Word r (e .word)
         (snoc_injective Tile r (e .word) long.
            (next_after (e .word) (e .occ)) p .fst))]

def extra_fresh (n : Nat) (r : Word) (hr : RightSpecial r)
  (F : List (Entry n))
  (m : Elem Word (snoc Tile r long.)
         (words (suc. n)
            (list_map (Entry n) (Entry (suc. n)) (ext n r hr) F)))
  : Empty
  ≔ match F [
| nil. ↦ m
| cons. e F ↦ match m [
  | inl. p ↦ ext_not_extra n r hr e (word_dec (e .word) r) p
  | inr. m ↦ extra_fresh n r hr F m]]

{` The new list contains every factor of length n + 1. `}
def step_here (n : Nat) (r : Word) (hr : RightSpecial r)
  (rlen : Id Nat (length Tile r) n) (u : Word)
  (ulen : Id Nat (length Tile u) n) (t : Tile)
  (hv : IsFactor (snoc Tile u t)) (e : Entry n) (q : Id Word u (e .word))
  (d : Sum (Id Word (e .word) r) (Not (Id Word (e .word) r)))
  : Sum (Id Word (snoc Tile u t) (snoc Tile r long.))
      (Id Word (snoc Tile u t) (ext_dec n r hr e d .word))
  ≔ match d [
| inl. q' ↦ match t [
  | long. ↦ inl. (ap (w ↦ snoc Tile w long.) (cat Word u (e .word) r q q'))
  | short. ↦ inr. (ap (w ↦ snoc Tile w short.) q)]
| inr. q' ↦ match tile_dec t (next_after (e .word) (e .occ)) [
  | inl. et ↦
      inr.
        (cat Word (snoc Tile u t) (snoc Tile (e .word) t)
           (snoc Tile (e .word) (next_after (e .word) (e .occ)))
           (ap (w ↦ snoc Tile w t) q) (ap (snoc Tile (e .word)) et))
  | inr. nt ↦
      absurd
        (Sum (Id Word (snoc Tile u t) (snoc Tile r long.))
           (Id Word (snoc Tile u t)
              (snoc Tile (e .word) (next_after (e .word) (e .occ)))))
        (q'
           (cat Word (e .word) u r (inv Word u (e .word) q)
              (rs_unique u r
                 (cat Nat (length Tile u) n (length Tile r) ulen
                    (inv Nat (length Tile r) n rlen))
                 (rs_of_two u t (next_after (e .word) (e .occ)) nt hv
                    (tr Word
                       (w ↦
                        IsFactor
                          (snoc Tile w (next_after (e .word) (e .occ))))
                       (e .word) u (inv Word u (e .word) q)
                       (factor_snoc_next (e .word) (e .occ)))) hr)))]]

def complete_step (n : Nat) (r : Word) (hr : RightSpecial r)
  (rlen : Id Nat (length Tile r) n) (u : Word)
  (ulen : Id Nat (length Tile u) n) (t : Tile)
  (hv : IsFactor (snoc Tile u t)) (F : List (Entry n))
  (m : Elem Word u (words n F))
  : Elem Word (snoc Tile u t) (words (suc. n) (next_factors n r hr rlen F))
  ≔ match F [
| nil. ↦ match m [ ]
| cons. e F ↦ match m [
  | inl. q ↦
    match step_here n r hr rlen u ulen t hv e q (word_dec (e .word) r) [
    | inl. p ↦ inl. p
    | inr. p ↦ inr. (inl. p)]
  | inr. m ↦ match complete_step n r hr rlen u ulen t hv F m [
    | inl. p ↦ inl. p
    | inr. p ↦ inr. (inr. p)]]]

def complete_suc (n : Nat) (r : Word) (hr : RightSpecial r)
  (rlen : Id Nat (length Tile r) n) (F : List (Entry n))
  (comp : (v : Word) → IsFactor v → Id Nat (length Tile v) n
          → Elem Word v (words n F)) (v : Word) (hv : IsFactor v)
  (vlen : Id Nat (length Tile v) (suc. n))
  : Elem Word v (words (suc. n) (next_factors n r hr rlen F))
  ≔ match v [
| nil. ↦
    absurd (Elem Word nil. (words (suc. n) (next_factors n r hr rlen F)))
      (no_zero_eq_suc n vlen)
| cons. x w ↦
    let sv ≔ snoc_view Tile x w in
    let hu : IsFactor (snoc Tile (sv .front) (sv .last))
      ≔ factor_rw (cons. x w) (snoc Tile (sv .front) (sv .last))
          (sv .whole) hv in
    let ulen : Id Nat (length Tile (sv .front)) n
      ≔ cat Nat (length Tile (sv .front)) (length Tile w) n (sv .len)
          (suc_injective (length Tile w) n vlen) in
    tr Word (z ↦ Elem Word z (words (suc. n) (next_factors n r hr rlen F)))
      (snoc Tile (sv .front) (sv .last)) (cons. x w)
      (inv Word (cons. x w) (snoc Tile (sv .front) (sv .last)) (sv .whole))
      (complete_step n r hr rlen (sv .front) ulen (sv .last) hu F
         (comp (sv .front)
            (factor_prefix (sv .front) (cons. (sv .last) nil.) hu) ulen))]

{` p (n) = n + 1. `}
def Complexity (n : Nat) : Type ≔ sig (
  factors : List (Entry n),
  count : Id Nat (length (Entry n) factors) (suc. n),
  distinct : NoDup Word (words n factors),
  complete : (v : Word) → IsFactor v → Id Nat (length Tile v) n
             → Elem Word v (words n factors) )

def empty_entry : Entry zero. ≔ (
  word ≔ nil.,
  len ≔ zero.,
  occ ≔ (l ≔ zero., s ≔ zero., strip ≔ origin_strip, legal ≔ ()))

def complete_zero (v : Word) (hv : IsFactor v)
  (vlen : Id Nat (length Tile v) zero.)
  : Elem Word v (words zero. (cons. empty_entry nil.))
  ≔ match v [
| nil. ↦ inl. nil.
| cons. x w ↦
    absurd (Elem Word (cons. x w) (words zero. (cons. empty_entry nil.)))
      (no_suc_eq_zero (length Tile w) vlen)]

def complexity (n : Nat) : Complexity n ≔ match n [
| zero. ↦ (
    factors ≔ cons. empty_entry nil.,
    count ≔ suc. zero.,
    distinct ≔ (m ↦ m, ()),
    complete ≔ complete_zero)
| suc. n ↦
    let C ≔ complexity n in
    let R ≔ right_special n in
    (factors ≔ next_factors n (R .word) (R .special) (R .len) (C .factors),
     count ≔
       suc.
         (cat Nat
            (length (Entry (suc. n))
               (list_map (Entry n) (Entry (suc. n))
                  (ext n (R .word) (R .special)) (C .factors)))
            (length (Entry n) (C .factors)) (suc. n)
            (length_map (Entry n) (Entry (suc. n))
               (ext n (R .word) (R .special)) (C .factors)) (C .count)),
     distinct ≔ (
       extra_fresh n (R .word) (R .special) (C .factors),
       nodup_ext n (R .word) (R .special) (C .factors) (C .distinct)),
     complete ≔
       complete_suc n (R .word) (R .special) (R .len) (C .factors)
         (C .complete))]

{` The three factors of length 2. `}
def factors_two
  : Id (List Word) (words 2 (complexity 2 .factors))
      (cons. (cons. long. (cons. long. nil.))
         (cons. (cons. long. (cons. short. nil.))
            (cons. (cons. short. (cons. long. nil.)) nil.)))
  ≔ refl _

{` The five factors of length 4. `}
def factors_four
  : Id (List Word) (words 4 (complexity 4 .factors))
      (cons. (cons. long. (cons. short. (cons. long. (cons. long. nil.))))
         (cons.
            (cons. short. (cons. long. (cons. long. (cons. short. nil.))))
            (cons.
               (cons. long. (cons. long. (cons. short. (cons. long. nil.))))
               (cons.
                  (cons. long.
                     (cons. short. (cons. long. (cons. short. nil.))))
                  (cons.
                     (cons. short.
                        (cons. long. (cons. short. (cons. long. nil.))))
                     nil.)))))
  ≔ refl _
