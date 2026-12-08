{` Phasons: shifting the window.

In the cut-and-project picture a point (l, s) of ℕ² is kept when its
internal coordinate l − s φ lies in the window (−1, φ): this is the
strip of cut_and_project.ny, and l − s φ is −φ times the conjugate x*
used there. Shift the window down by c = a − b φ, with natural
numbers a and b and 0 ≤ c < 1 (Shift): the point (l, s) is kept when
l − s φ + c = (a + l) − (b + s) φ lies in (−1, φ), that is when
(a + l, b + s) lies in the strip. These points are those of the walk
from step a + b on, translated back by (a, b) (shifted_window,
stays_or_moves), so the shifted window reads the Fibonacci word from
position a + b. Such shifts are dense in [0, 1), since the fractional
parts of the multiples of φ are; this is not formalised.

On each antidiagonal l + s = k the shifted window keeps either the
point P_k of the walk (Stays) or its neighbour P_k + (−1, 1) on the
antidiagonal (Moves), whose internal coordinate is lower by
1 + φ = φ² (stays_or_moves): lattice points leave the window at the
top while others enter at the bottom. A vertex moves only if it lies
high in the window, (s + 1) φ < l + 1 (moves_high), so the walk leaves
it by a short step and the next vertex does not move (moves_isolated);
the vertex of step 0 never moves.

In physical space this is the rearrangement LS ↔ SL. If the vertex of
step k + 1 moves, the vertices of steps k and k + 2 stay, the walk
reads LS at steps k and k + 1, and the shifted walk reads SL
(phason_flip). Everywhere else the two read the same letter
(phason_agree), so at every position the letters agree or belong to
one such flip (phason). For c = 2 − φ the first 18 letters of the two
words differ at positions 3, 4, 11, 12, 16 and 17 (example_flips), so
the vertices of steps 4, 12 and 17 move; the first of these moves is
example_move.

Not formalised: shifts by other real numbers; shifts by elements
b φ − a of ℤ[φ], which need the points of the strip outside the
quadrant; and shifts by 1 or more, under which neighbouring vertices
can move together. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"
import "complexity"

{` A shift of the window by c = a − b φ with 0 ≤ c < 1. `}
def Shift (a b : Nat) : Type
  ≔ Prod (PhiLe (zero., b) (a, zero.)) (PhiLt (a, zero.) (1, b))

{` The shifted window keeps the points of the walk from step a + b on,
translated back by (a, b). `}
def shifted_window (a b l s : Nat) (h : Strip (nat_add a l) (nat_add b s))
  : Id (Prod Nat Nat) (nat_add a l, nat_add b s)
      (walk_point (nat_add (nat_add a b) (nat_add l s)))
  ≔ tr Nat
      (k ↦ Id (Prod Nat Nat) (nat_add a l, nat_add b s) (walk_point k))
      (nat_add (nat_add a l) (nat_add b s))
      (nat_add (nat_add a b) (nat_add l s)) (nat_add_interchange a l b s)
      (strip_on_walk (nat_add a l) (nat_add b s) h)

def shifted_point (a b k : Nat) : Prod Nat Nat
  ≔ walk_point (nat_add (nat_add a b) k)

def shifted_letter (a b k : Nat) : Tile
  ≔ fib_word (nat_add (nat_add a b) k)

{` The vertex of step k of the shifted walk is P_k, translated by (a, b),
or its neighbour on the antidiagonal. `}
def Stays (a b k : Nat) : Type
  ≔ Id (Prod Nat Nat) (shifted_point a b k)
      (nat_add a (walk_point k .fst), nat_add b (walk_point k .snd))

def Moves (a b k : Nat) : Type
  ≔ Id (Prod Nat Nat)
      (move (shifted_point a b k .fst) (shifted_point a b k .snd) long.)
      (nat_add a (walk_point k .fst), suc. (nat_add b (walk_point k .snd)))

def phi_le_lt_add (z w x y : NPhi) (k : PhiLe z w) (h : PhiLt x y)
  : PhiLt (np_add z x) (np_add w y)
  ≔ phi_lt_rw (np_add x z) (np_add z x) (np_add y w) (np_add w y)
      (np_add_comm x z) (np_add_comm y w) (phi_lt_add x y z w h k)

{` Comparing a point (l, s) of the strip with a point (L, S') of the
strip on the antidiagonal of (a + l, b + s). It is not ahead: if
a + l < L then L < (S' + 1) φ ≤ (b + s) φ ≤ a + s φ < a + l + 1 ≤ L. `}
def not_ahead (a b l s L S' : Nat) (sh : Shift a b) (hP : Strip l s)
  (hQ : Strip L S')
  (e : Id Nat (nat_add L S') (nat_add (nat_add a l) (nat_add b s)))
  (big : Le (suc. (nat_add a l)) L)
  : Empty
  ≔
  let x1 : PhiLt (L, zero.) (zero., nat_add b s)
    ≔ phi_lt_le_trans (L, zero.) (zero., suc. S') (zero., nat_add b s)
        (hQ .snd)
        (phi_le_of_cle (zero., suc. S') (zero., nat_add b s)
           ((), shorts_from_sum L S' (nat_add a l) (nat_add b s) e big)) in
  let x2 : PhiLt (zero., nat_add b s) (suc. (nat_add a l), zero.)
    ≔ phi_le_lt_add (zero., b) (a, zero.) (zero., s) (suc. l, zero.)
        (sh .fst) (hP .fst) in
  phi_lt_irrefl (L, zero.)
    (phi_lt_le_trans (L, zero.) (suc. (nat_add a l), zero.) (L, zero.)
       (phi_lt_trans (L, zero.) (zero., nat_add b s)
          (suc. (nat_add a l), zero.) x1 x2)
       (phi_le_of_cle (suc. (nat_add a l), zero.) (L, zero.) (big, ())))

{` Nor more than one step behind: if L + 2 ≤ a + l then
1 + (b + s + 2) φ ≤ 1 + S' φ < L + 2 ≤ a + l < 1 + (b + s + 1) φ. `}
def not_behind (a b l s L S' : Nat) (sh : Shift a b) (hP : Strip l s)
  (hQ : Strip L S')
  (e : Id Nat (nat_add L S') (nat_add (nat_add a l) (nat_add b s)))
  (small : Le (suc. (suc. L)) (nat_add a l))
  : Empty
  ≔
  let X : Nat ≔ suc. (suc. (nat_add b s)) in
  let y1 : PhiLt (1, S') (suc. (suc. L), zero.)
    ≔ phi_lt_add (zero., S') (suc. L, zero.) (1, zero.) (1, zero.)
        (hQ .fst) (phi_le_refl (1, zero.)) in
  let y2 : PhiLt (nat_add a l, zero.) (1, suc. (nat_add b s))
    ≔ phi_lt_add (a, zero.) (1, b) (l, zero.) (zero., suc. s) (sh .snd)
        (phi_lt_weaken (l, zero.) (zero., suc. s) (hP .snd)) in
  let lo : PhiLe (1, X) (1, S')
    ≔ phi_le_of_cle (1, X) (1, S')
        (le_refl 1, le_swap_sum L S' (nat_add a l) (nat_add b s) 2 e small)
    in
  let hi : PhiLe (1, suc. (nat_add b s)) (1, X)
    ≔ phi_le_of_cle (1, suc. (nat_add b s)) (1, X)
        (le_refl 1, le_suc (suc. (nat_add b s))) in
  phi_lt_irrefl (1, X)
    (phi_le_lt_trans (1, X) (1, S') (1, X) lo
       (phi_lt_le_trans (1, S') (1, suc. (nat_add b s)) (1, X)
          (phi_lt_trans (1, S') (nat_add a l, zero.)
             (1, suc. (nat_add b s))
             (phi_lt_le_trans (1, S') (suc. (suc. L), zero.)
                (nat_add a l, zero.) y1
                (phi_le_of_cle (suc. (suc. L), zero.) (nat_add a l, zero.)
                   (small, ()))) y2) hi))

def shift_compare (a b l s L S' : Nat) (sh : Shift a b) (hP : Strip l s)
  (hQ : Strip L S')
  (e : Id Nat (nat_add L S') (nat_add (nat_add a l) (nat_add b s)))
  : Sum (Id Nat L (nat_add a l)) (Id Nat (suc. L) (nat_add a l))
  ≔ match le_dec (suc. (nat_add a l)) L [
| inl. big ↦
    absurd (Sum (Id Nat L (nat_add a l)) (Id Nat (suc. L) (nat_add a l)))
      (not_ahead a b l s L S' sh hP hQ e big)
| inr. nbig ↦ match le_dec (suc. (suc. L)) (nat_add a l) [
  | inl. small ↦
      absurd (Sum (Id Nat L (nat_add a l)) (Id Nat (suc. L) (nat_add a l)))
        (not_behind a b l s L S' sh hP hQ e small)
  | inr. nsmall ↦ match le_dec (suc. L) (nat_add a l) [
    | inl. le ↦
        inr.
          (le_antisym (suc. L) (nat_add a l) le
             (lt_from_not_le (suc. (suc. L)) (nat_add a l) nsmall))
    | inr. nle ↦
        inl.
          (le_antisym L (nat_add a l)
             (lt_from_not_le (suc. (nat_add a l)) L nbig)
             (lt_from_not_le (suc. L) (nat_add a l) nle))]]]

def stays_or_moves (a b : Nat) (sh : Shift a b) (k : Nat)
  : Sum (Stays a b k) (Moves a b k)
  ≔
  let P ≔ walk_point k in
  let Q ≔ shifted_point a b k in
  let e
    : Id Nat (nat_add (Q .fst) (Q .snd))
        (nat_add (nat_add a (P .fst)) (nat_add b (P .snd)))
    ≔ cat Nat (nat_add (Q .fst) (Q .snd)) (nat_add (nat_add a b) k)
        (nat_add (nat_add a (P .fst)) (nat_add b (P .snd)))
        (walk_point_sum (nat_add (nat_add a b) k))
        (cat Nat (nat_add (nat_add a b) k)
           (nat_add (nat_add a b) (nat_add (P .fst) (P .snd)))
           (nat_add (nat_add a (P .fst)) (nat_add b (P .snd)))
           (ap (nat_add (nat_add a b))
              (inv Nat (nat_add (P .fst) (P .snd)) k (walk_point_sum k)))
           (nat_add_interchange a b (P .fst) (P .snd))) in
  match
    shift_compare a b (P .fst) (P .snd) (Q .fst) (Q .snd) sh
      (walk_point_strip k) (walk_point_strip (nat_add (nat_add a b) k)) e [
  | inl. el ↦
      inl.
        (el,
         nat_add_cancel_left (nat_add a (P .fst)) (Q .snd)
           (nat_add b (P .snd))
           (cat Nat (nat_add (nat_add a (P .fst)) (Q .snd))
              (nat_add (Q .fst) (Q .snd))
              (nat_add (nat_add a (P .fst)) (nat_add b (P .snd)))
              (ap (x ↦ nat_add x (Q .snd))
                 (inv Nat (Q .fst) (nat_add a (P .fst)) el)) e))
  | inr. el ↦
      inr.
        (el,
         nat_add_cancel_left (Q .fst) (Q .snd) (suc. (nat_add b (P .snd)))
           (cat Nat (nat_add (Q .fst) (Q .snd))
              (nat_add (nat_add a (P .fst)) (nat_add b (P .snd)))
              (nat_add (Q .fst) (suc. (nat_add b (P .snd)))) e
              (cat Nat (nat_add (nat_add a (P .fst)) (nat_add b (P .snd)))
                 (nat_add (suc. (Q .fst)) (nat_add b (P .snd)))
                 (nat_add (Q .fst) (suc. (nat_add b (P .snd))))
                 (ap (x ↦ nat_add x (nat_add b (P .snd)))
                    (inv Nat (suc. (Q .fst)) (nat_add a (P .fst)) el))
                 (nat_add_suc_left (Q .fst) (nat_add b (P .snd))))))]

{` A vertex that moves lies high in the window: (s + 1) φ < l + 1, since
(b + s + 1) φ < a + l < 1 + b φ + l. `}
def moves_high (a b : Nat) (sh : Shift a b) (k : Nat) (m : Moves a b k)
  : AbovePhi (suc. (walk_point k .fst)) (suc. (walk_point k .snd))
  ≔
  let l ≔ walk_point k .fst in
  let s ≔ walk_point k .snd in
  let Q ≔ shifted_point a b k in
  let x1 : PhiLt (zero., suc. (nat_add b s)) (nat_add a l, zero.)
    ≔ phi_lt_rw (zero., Q .snd) (zero., suc. (nat_add b s))
        (suc. (Q .fst), zero.) (nat_add a l, zero.) (zero., m .snd)
        (m .fst, zero.) (walk_point_strip (nat_add (nat_add a b) k) .fst)
    in
  let x2 : PhiLt (nat_add a l, zero.) (nat_add 1 l, b)
    ≔ phi_lt_add (a, zero.) (1, b) (l, zero.) (l, zero.) (sh .snd)
        (phi_le_refl (l, zero.)) in
  phi_lt_cancel_left (zero., suc. s) (suc. l, zero.) (zero., b)
    (phi_lt_rw (zero., suc. (nat_add b s)) (zero., suc. (nat_add b s))
       (nat_add 1 l, b) (suc. (nat_add zero. l), b)
       (zero., suc. (refl (nat_add b s)))
       (nat_add_suc_left zero. l, refl b)
       (phi_lt_trans (zero., suc. (nat_add b s)) (nat_add a l, zero.)
          (nat_add 1 l, b) x1 x2))

def high_short (l s : Nat) (h : AbovePhi (suc. l) (suc. s))
  : Id Tile (next_tile l s) short.
  ≔ tile_short l s (phi_compare (suc. l) s) h

def not_high_after (l s : Nat) (hP : Strip l s)
  (h : AbovePhi (suc. l) (suc. (suc. s)))
  : Empty
  ≔ phi_lt_asym (zero., suc. (suc. s)) (suc. l, zero.) h
      (phi_lt_add (l, zero.) (zero., suc. s) (1, zero.) (zero., 1)
         (hP .snd) (phi_lt_weaken (1, zero.) (zero., 1) one_lt_phi))

def moves_isolated (a b : Nat) (sh : Shift a b) (k : Nat) (m : Moves a b k)
  (m' : Moves a b (suc. k))
  : Empty
  ≔
  let l ≔ walk_point k .fst in
  let s ≔ walk_point k .snd in
  not_high_after l s (walk_point_strip k)
    (tr Tile
       (t ↦ AbovePhi (suc. (move l s t .fst)) (suc. (move l s t .snd)))
       (next_tile l s) short. (high_short l s (moves_high a b sh k m))
       (moves_high a b sh (suc. k) m'))

def stays_at_zero (a b : Nat) (sh : Shift a b) (m : Moves a b zero.)
  : Empty
  ≔ phi_lt_asym (zero., 1) (1, zero.) (moves_high a b sh zero. m)
      one_lt_phi

{` The letters. `}
def no_id_suc (n : Nat) (p : Id Nat (suc. n) n) : Empty
  ≔ no_suc_le_self n
      (le_from_id_upper (suc. n) (suc. n) n p (le_refl (suc. n)))

def no_id_suc2 (n : Nat) (p : Id Nat (suc. (suc. n)) n) : Empty
  ≔ no_suc_le_self n
      (le_trans (suc. n) (suc. (suc. n)) n (le_suc (suc. n))
         (le_from_id_upper (suc. (suc. n)) (suc. (suc. n)) n p
            (le_refl (suc. (suc. n)))))

def tiles_agree (a l s L S' : Nat) (t t' : Tile)
  (e0 : Id Nat L (nat_add a l))
  (e1 : Id Nat (move L S' t' .fst) (nat_add a (move l s t .fst)))
  : Id Tile t' t
  ≔ match t, t' [
| long., long. ↦ refl (long. : Tile)
| short., short. ↦ refl (short. : Tile)
| long., short. ↦
    absurd (Id Tile short. long.)
      (no_id_suc (nat_add a l)
         (cat Nat (suc. (nat_add a l)) L (nat_add a l)
            (inv Nat L (suc. (nat_add a l)) e1) e0))
| short., long. ↦
    absurd (Id Tile long. short.)
      (no_id_suc L
         (cat Nat (suc. L) (nat_add a l) L e1 (inv Nat L (nat_add a l) e0)))]

def tiles_into (a b l s L S' : Nat) (t t' : Tile)
  (e0 : Id Nat L (nat_add a l)) (f0 : Id Nat S' (nat_add b s))
  (e1 : Id Nat (suc. (move L S' t' .fst)) (nat_add a (move l s t .fst)))
  (f1 : Id Nat (move L S' t' .snd) (suc. (nat_add b (move l s t .snd))))
  : Prod (Id Tile t long.) (Id Tile t' short.)
  ≔ match t, t' [
| long., short. ↦ (refl (long. : Tile), refl (short. : Tile))
| long., long. ↦
    absurd (Prod (Id Tile long. long.) (Id Tile long. short.))
      (no_id_suc (nat_add b s)
         (cat Nat (suc. (nat_add b s)) S' (nat_add b s)
            (inv Nat S' (suc. (nat_add b s)) f1) f0))
| short., short. ↦
    absurd (Prod (Id Tile short. long.) (Id Tile short. short.))
      (no_id_suc L
         (cat Nat (suc. L) (nat_add a l) L e1 (inv Nat L (nat_add a l) e0)))
| short., long. ↦
    absurd (Prod (Id Tile short. long.) (Id Tile long. short.))
      (no_id_suc2 L
         (cat Nat (suc. (suc. L)) (nat_add a l) L e1
            (inv Nat L (nat_add a l) e0)))]

def tiles_out (a l s L S' : Nat) (t t' : Tile)
  (e0 : Id Nat (suc. L) (nat_add a l))
  (e1 : Id Nat (move L S' t' .fst) (nat_add a (move l s t .fst)))
  : Prod (Id Tile t short.) (Id Tile t' long.)
  ≔ match t, t' [
| short., long. ↦ (refl (short. : Tile), refl (long. : Tile))
| long., long. ↦
    absurd (Prod (Id Tile long. short.) (Id Tile long. long.))
      (no_id_suc (nat_add a l)
         (cat Nat (suc. (nat_add a l)) (suc. L) (nat_add a l)
            (inv Nat (suc. L) (suc. (nat_add a l)) e1) e0))
| short., short. ↦
    absurd (Prod (Id Tile short. short.) (Id Tile short. long.))
      (no_id_suc L
         (cat Nat (suc. L) (nat_add a l) L e0 (inv Nat L (nat_add a l) e1)))
| long., short. ↦
    absurd (Prod (Id Tile long. short.) (Id Tile short. long.))
      (no_id_suc2 L
         (cat Nat (suc. (suc. L)) (suc. (nat_add a l)) L (suc. e0)
            (inv Nat L (suc. (nat_add a l)) e1)))]

{` Where no vertex moves, the two walks read the same letter. `}
def phason_agree (a b k : Nat) (s0 : Stays a b k) (s1 : Stays a b (suc. k))
  : Id Tile (shifted_letter a b k) (fib_word k)
  ≔ tiles_agree a (walk_point k .fst) (walk_point k .snd)
      (shifted_point a b k .fst) (shifted_point a b k .snd) (fib_word k)
      (shifted_letter a b k) (s0 .fst) (s1 .fst)

{` A phason flip: where the vertex of step k + 1 moves, those of steps k
and k + 2 stay, the walk reads LS and the shifted walk reads SL. `}
def phason_flip (a b : Nat) (sh : Shift a b) (k : Nat)
  (m : Moves a b (suc. k))
  : Prod (Prod (Stays a b k) (Stays a b (suc. (suc. k))))
      (Prod
         (Prod (Id Tile (fib_word k) long.)
            (Id Tile (fib_word (suc. k)) short.))
         (Prod (Id Tile (shifted_letter a b k) short.)
            (Id Tile (shifted_letter a b (suc. k)) long.)))
  ≔
  let s0 : Stays a b k ≔ match stays_or_moves a b sh k [
  | inl. s ↦ s
  | inr. m0 ↦ absurd (Stays a b k) (moves_isolated a b sh k m0 m)] in
  let s2 : Stays a b (suc. (suc. k))
    ≔ match stays_or_moves a b sh (suc. (suc. k)) [
  | inl. s ↦ s
  | inr. m2 ↦
      absurd (Stays a b (suc. (suc. k)))
        (moves_isolated a b sh (suc. k) m m2)] in
  let into
    ≔ tiles_into a b (walk_point k .fst) (walk_point k .snd)
        (shifted_point a b k .fst) (shifted_point a b k .snd) (fib_word k)
        (shifted_letter a b k) (s0 .fst) (s0 .snd) (m .fst) (m .snd) in
  let out
    ≔ tiles_out a (walk_point (suc. k) .fst) (walk_point (suc. k) .snd)
        (shifted_point a b (suc. k) .fst) (shifted_point a b (suc. k) .snd)
        (fib_word (suc. k)) (shifted_letter a b (suc. k)) (m .fst)
        (s2 .fst) in
  ((s0, s2), ((into .fst, out .fst), (into .snd, out .snd)))

{` At every position the letters agree, or they are the first or the
second letter of a flip. `}
def phason (a b : Nat) (sh : Shift a b) (k : Nat)
  : Sum (Id Tile (shifted_letter a b k) (fib_word k))
      (Sum
         (Prod (Moves a b (suc. k))
            (Prod (Id Tile (fib_word k) long.)
               (Id Tile (shifted_letter a b k) short.)))
         (Prod (Moves a b k)
            (Prod (Id Tile (fib_word k) short.)
               (Id Tile (shifted_letter a b k) long.))))
  ≔ match stays_or_moves a b sh k [
| inl. s0 ↦ match stays_or_moves a b sh (suc. k) [
  | inl. s1 ↦ inl. (phason_agree a b k s0 s1)
  | inr. m1 ↦
      let f ≔ phason_flip a b sh k m1 in
      inr. (inl. (m1, (f .snd .fst .fst, f .snd .snd .fst)))]
| inr. m0 ↦ match stays_or_moves a b sh (suc. k) [
  | inl. s1 ↦
      let out
        ≔ tiles_out a (walk_point k .fst) (walk_point k .snd)
            (shifted_point a b k .fst) (shifted_point a b k .snd)
            (fib_word k) (shifted_letter a b k) (m0 .fst) (s1 .fst) in
      inr. (inr. (m0, (out .fst, out .snd)))
  | inr. m1 ↦
      absurd
        (Sum (Id Tile (shifted_letter a b k) (fib_word k))
           (Sum
              (Prod (Moves a b (suc. k))
                 (Prod (Id Tile (fib_word k) long.)
                    (Id Tile (shifted_letter a b k) short.)))
              (Prod (Moves a b k)
                 (Prod (Id Tile (fib_word k) short.)
                    (Id Tile (shifted_letter a b k) long.)))))
        (moves_isolated a b sh k m0 m1)]]

{` The shift by c = 2 − φ. `}
def example_shift : Shift 2 1 ≔ ((2, ((), ())), (2, ((), ())))

def example_move : Moves 2 1 4 ≔ refl _

def diff_from (i : Nat) (u v : Word) : List Nat ≔ match u [
| nil. ↦ nil.
| cons. x u ↦ match v [
  | nil. ↦ nil.
  | cons. y v ↦ match tile_dec x y [
    | inl. _ ↦ diff_from (suc. i) u v
    | inr. _ ↦ cons. i (diff_from (suc. i) u v)]]]

def example_flips
  : Id (List Nat)
      (diff_from zero. (walk_word 18 zero. zero.) (walk_word 18 2 1))
      (cons. 3 (cons. 4 (cons. 11 (cons. 12 (cons. 16 (cons. 17 nil.))))))
  ≔ refl _
