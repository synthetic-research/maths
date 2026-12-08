{` The Fibonacci word by cut and project.

A point (l, s) of ℕ² is the end of a run of l long and s short tiles.
With lengths φ and 1 it sits at x = s + l φ in ℤ[φ], whose Galois
conjugate is x* = (s + l) − l φ. The model set takes the points whose
conjugate lies in the window [−1, φ − 1) (Window). In the plane this is
the strip s φ < l + 1, l < (s + 1) φ (Strip), and the two agree
(window_strip, strip_window). The comparisons are those of lib/golden.ny,
so no real numbers are needed.

The walk starts at the origin and takes a long step when that step stays
in the strip, a short step otherwise. It never leaves the strip, and
every point of the strip lies on it (strip_on_walk), since the strip
meets each antidiagonal l + s = k only once (strip_unique). So the
vertices of the tiling are exactly the model set in the quadrant.

The map (l, s) ↦ (s + l, l) multiplies x by φ. It sends a long step of
the walk to a long step and a short step, and a short step to a long
step: the substitution L ↦ LS, S ↦ L (inflate_legal). So the walk reads
every generation of the substitution (walk_reads_generation). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/golden"
import "fibonacci"

{` The strip, and the window on the conjugate. Their elements are pairs of
certificates of lib/golden.ny, which are data, so Strip l s and
Window l s are not propositions: an element says how (l, s) lies in the
strip, not only that it does. `}
def Strip (l s : Nat) : Type
  ≔ Prod (AbovePhi (suc. l) s) (BelowPhi l (suc. s))

def Window (l s : Nat) : Type
  ≔ Prod (PhiLe (zero., l) (suc. (nat_add s l), zero.))
      (PhiLt (suc. (nat_add s l), zero.) (zero., suc. l))

def origin_strip : Strip zero. zero. ≔ (
  above_phi_zero zero.,
  below_phi_zero zero.)

{` If s φ < l + 1 then s + l + 1 < (l + 1) φ: multiply the second by φ,
and use φ² = φ + 1. `}
def below_at_image (l s : Nat) (a : AbovePhi (suc. l) s)
  : BelowPhi (suc. (nat_add s l)) (suc. l)
  ≔ phi_lt_unphi (suc. (nat_add s l), zero.) (zero., suc. l)
      (phi_lt_add (zero., s) (suc. l, zero.) (zero., suc. l)
         (zero., suc. l) a (phi_le_refl (zero., suc. l)))

{` If l + 1 < (s + 1) φ then (l + 1) φ < s + l + 2. `}
def above_after_image (l s : Nat) (b : BelowPhi (suc. l) (suc. s))
  : AbovePhi (suc. (suc. (nat_add s l))) (suc. l)
  ≔ phi_lt_unphi (zero., suc. l) (suc. (suc. (nat_add s l)), zero.)
      (phi_lt_rw (suc. l, nat_add zero. (suc. l))
         (suc. l, nat_add zero. (suc. l))
         (zero., suc. (nat_add (suc. s) l))
         (zero., suc. (suc. (nat_add s l)))
         (refl (suc. l, nat_add zero. (suc. l)))
         (refl (zero. : Nat), suc. (nat_add_suc_left s l))
         (phi_lt_add (suc. l, zero.) (zero., suc. s) (zero., suc. l)
            (zero., suc. l) b (phi_le_refl (zero., suc. l))))

def strip_window (l s : Nat) (h : Strip l s) : Window l s ≔ (
  phi_le_unphi (zero., l) (suc. (nat_add s l), zero.)
    (phi_le_rw (l, nat_add zero. l) (l, nat_add zero. l)
       (zero., nat_add (suc. s) l) (zero., suc. (nat_add s l))
       (refl (l, nat_add zero. l))
       (refl (zero. : Nat), nat_add_suc_left s l)
       (phi_le_add (l, zero.) (zero., suc. s) (zero., l) (zero., l)
          (phi_lt_weaken (l, zero.) (zero., suc. s) (h .snd))
          (phi_le_refl (zero., l)))),
  below_at_image l s (h .fst))

{` The converse. Equality is excluded because φ is irrational, which is
where phi_compare enters. `}
def window_strip (l s : Nat) (w : Window l s) : Strip l s ≔ (
  phi_lt_cancel (zero., s) (suc. l, zero.) (zero., suc. l)
    (phi_lt_phi (suc. (nat_add s l), zero.) (zero., suc. l) (w .snd)),
  match phi_compare l s [
  | inl. b ↦ b
  | inr. a ↦
      absurd (BelowPhi l (suc. s))
        (phi_lt_le_absurd (zero., suc. s) (l, zero.) a
           (phi_le_cancel (l, zero.) (zero., suc. s) (zero., l)
              (phi_le_rw (l, nat_add zero. l) (l, nat_add zero. l)
                 (zero., suc. (nat_add s l)) (zero., nat_add (suc. s) l)
                 (refl (l, nat_add zero. l))
                 (refl (zero. : Nat),
                  inv Nat (nat_add (suc. s) l) (suc. (nat_add s l))
                    (nat_add_suc_left s l))
                 (phi_le_phi (zero., l) (suc. (nat_add s l), zero.)
                    (w .fst)))))])

{` The next tile from (l, s) is long when l + 1 < (s + 1) φ, that is
when the long step stays in the strip, and short otherwise. `}
def Decision (l s : Nat) : Type
  ≔ Sum (BelowPhi (suc. l) (suc. s)) (AbovePhi (suc. l) (suc. s))

def tile_of (l s : Nat) (c : Decision l s) : Tile ≔ match c [
| inl. _ ↦ long.
| inr. _ ↦ short.]

def next_tile (l s : Nat) : Tile ≔ tile_of l s (phi_compare (suc. l) s)

def tile_long (l s : Nat) (c : Decision l s)
  (b : BelowPhi (suc. l) (suc. s))
  : Id Tile (tile_of l s c) long.
  ≔ match c [
| inl. _ ↦ refl long.
| inr. a ↦
    absurd (Id Tile short. long.)
      (phi_lt_asym (suc. l, zero.) (zero., suc. s) b a)]

def tile_short (l s : Nat) (c : Decision l s)
  (a : AbovePhi (suc. l) (suc. s))
  : Id Tile (tile_of l s c) short.
  ≔ match c [
| inl. b ↦
    absurd (Id Tile long. short.)
      (phi_lt_asym (suc. l, zero.) (zero., suc. s) b a)
| inr. _ ↦ refl short.]

def below_of_long (l s : Nat) (c : Decision l s)
  (e : Id Tile (tile_of l s c) long.)
  : BelowPhi (suc. l) (suc. s)
  ≔ match c [
| inl. b ↦ b
| inr. _ ↦ absurd (BelowPhi (suc. l) (suc. s)) (no_short_eq_long e)]

def above_of_short (l s : Nat) (c : Decision l s)
  (e : Id Tile (tile_of l s c) short.)
  : AbovePhi (suc. l) (suc. s)
  ≔ match c [
| inl. _ ↦ absurd (AbovePhi (suc. l) (suc. s)) (no_long_eq_short e)
| inr. a ↦ a]

def strip_long (l s : Nat) (h : Strip l s) (b : BelowPhi (suc. l) (suc. s))
  : Strip (suc. l) s
  ≔ (above_phi_suc (suc. l) s (h .fst), b)

def strip_short (l s : Nat) (h : Strip l s)
  (a : AbovePhi (suc. l) (suc. s))
  : Strip l (suc. s)
  ≔ (a, below_phi_suc l (suc. s) (h .snd))

{` The walk takes a long step exactly when the long step stays in the
strip. `}
def long_step_in_strip (l s : Nat) (h : Strip l s)
  (e : Id Tile (next_tile l s) long.)
  : Strip (suc. l) s
  ≔ strip_long l s h (below_of_long l s (phi_compare (suc. l) s) e)

def long_step_from_strip (l s : Nat) (h : Strip (suc. l) s)
  : Id Tile (next_tile l s) long.
  ≔ tile_long l s (phi_compare (suc. l) s) (h .snd)

def short_step_in_strip (l s : Nat) (h : Strip l s)
  (e : Id Tile (next_tile l s) short.)
  : Strip l (suc. s)
  ≔ strip_short l s h (above_of_short l s (phi_compare (suc. l) s) e)

{` The points of the walk. `}
def move (l s : Nat) (t : Tile) : Prod Nat Nat ≔ match t [
| long. ↦ (suc. l, s)
| short. ↦ (l, suc. s)]

{` One step of the walk. The walk passes the point to step once, so that
evaluating it takes linear rather than exponential time. `}
def step (p : Prod Nat Nat) : Prod Nat Nat
  ≔ move (p .fst) (p .snd) (next_tile (p .fst) (p .snd))

def walk_point (k : Nat) : Prod Nat Nat ≔ match k [
| zero. ↦ (zero., zero.)
| suc. k ↦ step (walk_point k)]

{` The infinite Fibonacci word, letter by letter. `}
def fib_word (k : Nat) : Tile
  ≔ next_tile (walk_point k .fst) (walk_point k .snd)

def strip_step (l s : Nat) (h : Strip l s) (c : Decision l s)
  : Strip (move l s (tile_of l s c) .fst) (move l s (tile_of l s c) .snd)
  ≔ match c [ inl. b ↦ strip_long l s h b | inr. a ↦ strip_short l s h a ]

def walk_point_strip (k : Nat)
  : Strip (walk_point k .fst) (walk_point k .snd)
  ≔ match k [
| zero. ↦ origin_strip
| suc. k ↦
    strip_step (walk_point k .fst) (walk_point k .snd) (walk_point_strip k)
      (phi_compare (suc. (walk_point k .fst)) (walk_point k .snd))]

def move_sum (l s : Nat) (t : Tile)
  : Id Nat (nat_add (move l s t .fst) (move l s t .snd))
      (suc. (nat_add l s))
  ≔ match t [
| long. ↦ nat_add_suc_left l s
| short. ↦ refl (suc. (nat_add l s))]

def walk_point_sum (k : Nat)
  : Id Nat (nat_add (walk_point k .fst) (walk_point k .snd)) k
  ≔ match k [
| zero. ↦ refl (zero. : Nat)
| suc. k ↦
    cat Nat (nat_add (walk_point (suc. k) .fst) (walk_point (suc. k) .snd))
      (suc. (nat_add (walk_point k .fst) (walk_point k .snd))) (suc. k)
      (move_sum (walk_point k .fst) (walk_point k .snd)
         (next_tile (walk_point k .fst) (walk_point k .snd)))
      (suc. (walk_point_sum k))]

{` Two points of the strip on one antidiagonal coincide. If l' < l on
the same antidiagonal then s < s', and (s + 1) φ ≤ s' φ < l' + 1 ≤ l
< (s + 1) φ. `}
def strip_crossing (l s l' s' : Nat) (h : Strip l s) (h' : Strip l' s')
  (ll : Le (suc. l') l) (ss : Le (suc. s) s')
  : Empty
  ≔ phi_lt_irrefl (zero., suc. s)
      (phi_le_lt_trans (zero., suc. s) (zero., s') (zero., suc. s)
         (phi_le_of_cle (zero., suc. s) (zero., s') ((), ss))
         (phi_lt_trans (zero., s') (suc. l', zero.) (zero., suc. s)
            (h' .fst)
            (phi_le_lt_trans (suc. l', zero.) (l, zero.) (zero., suc. s)
               (phi_le_of_cle (suc. l', zero.) (l, zero.) (ll, ()))
               (h .snd))))

def shorts_from_sum (l s l' s' : Nat)
  (e : Id Nat (nat_add l s) (nat_add l' s')) (ll : Le (suc. l') l)
  : Le (suc. s) s'
  ≔ match le_dec (suc. s) s' [
| inl. ss ↦ ss
| inr. n ↦
    absurd (Le (suc. s) s')
      (no_suc_le_self (nat_add l' s')
         (le_from_id_upper (suc. (nat_add l' s')) (nat_add l s)
            (nat_add l' s') e
            (le_from_id (nat_add (suc. l') s') (suc. (nat_add l' s'))
               (nat_add l s) (nat_add_suc_left l' s')
               (add_le_add (suc. l') l s' s ll
                  (lt_from_not_le (suc. s) s' n)))))]

def strip_unique (l s l' s' : Nat) (h : Strip l s) (h' : Strip l' s')
  (e : Id Nat (nat_add l s) (nat_add l' s'))
  : Id Nat l l'
  ≔ match le_dec (suc. l') l [
| inl. ll ↦
    absurd (Id Nat l l')
      (strip_crossing l s l' s' h h' ll (shorts_from_sum l s l' s' e ll))
| inr. n ↦ match le_dec (suc. l) l' [
  | inl. ll ↦
      absurd (Id Nat l l')
        (strip_crossing l' s' l s h' h ll
           (shorts_from_sum l' s' l s
              (inv Nat (nat_add l s) (nat_add l' s') e) ll))
  | inr. n' ↦
      le_antisym l l' (lt_from_not_le (suc. l') l n)
        (lt_from_not_le (suc. l) l' n')]]

{` Every point of the strip lies on the walk, at the step given by its
antidiagonal. `}
def strip_on_walk (l s : Nat) (h : Strip l s)
  : Id (Prod Nat Nat) (l, s) (walk_point (nat_add l s))
  ≔
  let k ≔ nat_add l s in
  let p ≔ walk_point k in
  let e : Id Nat (nat_add l s) (nat_add (p .fst) (p .snd))
    ≔ inv Nat (nat_add (p .fst) (p .snd)) k (walk_point_sum k) in
  let el : Id Nat l (p .fst)
    ≔ strip_unique l s (p .fst) (p .snd) h (walk_point_strip k) e in
  (el,
   nat_add_cancel_left (p .fst) s (p .snd)
     (cat Nat (nat_add (p .fst) s) (nat_add l s)
        (nat_add (p .fst) (p .snd))
        (ap (x ↦ nat_add x s) (inv Nat l (p .fst) el)) e))

{` Words read by the walk. Legal l s u says that u is the word the walk
reads from (l, s). `}
def Legal (l s : Nat) (u : Word) : Type ≔ match u [
| nil. ↦ Unit
| cons. t v ↦ match t [
  | long. ↦ Prod (Id Tile (next_tile l s) long.) (Legal (suc. l) s v)
  | short. ↦ Prod (Id Tile (next_tile l s) short.) (Legal l (suc. s) v)]]

{` The k tiles read from (l, s). `}
def walk_word (k l s : Nat) : Word ≔ match k [
| zero. ↦ nil.
| suc. k ↦ walk_tile k l s (next_tile l s)]

and walk_tile (k l s : Nat) (t : Tile) : Word ≔ match t [
| long. ↦ cons. long. (walk_word k (suc. l) s)
| short. ↦ cons. short. (walk_word k l (suc. s))]

def legal_walk (u : Word) (l s : Nat) (g : Legal l s u)
  : Id Word (walk_word (length Tile u) l s) u
  ≔ match u [
| nil. ↦ nil.
| cons. t v ↦ match t [
  | long. ↦
      tr Tile
        (x ↦ Id Word (walk_tile (length Tile v) l s x) (cons. long. v))
        long. (next_tile l s) (inv Tile (next_tile l s) long. (g .fst))
        (cons. (refl long.) (legal_walk v (suc. l) s (g .snd)))
  | short. ↦
      tr Tile
        (x ↦ Id Word (walk_tile (length Tile v) l s x) (cons. short. v))
        short. (next_tile l s) (inv Tile (next_tile l s) short. (g .fst))
        (cons. (refl short.) (legal_walk v l (suc. s) (g .snd)))]]

{` Self-similarity. From a point of the strip, the image under
(l, s) ↦ (s + l, l) of a word read by the walk is read by the walk from
the image point. `}
def inflate_legal (u : Word) (l s : Nat) (h : Strip l s) (g : Legal l s u)
  : Legal (nat_add s l) l (inflate u)
  ≔ match u [
| nil. ↦ ()
| cons. t v ↦ match t [
  | long. ↦
      let b ≔ below_of_long l s (phi_compare (suc. l) s) (g .fst) in
      (tile_long (nat_add s l) l (phi_compare (suc. (nat_add s l)) l)
         (below_at_image l s (h .fst)),
       (tile_short (suc. (nat_add s l)) l
          (phi_compare (suc. (suc. (nat_add s l))) l)
          (above_after_image l s b),
        inflate_legal v (suc. l) s (strip_long l s h b) (g .snd)))
  | short. ↦
      let a ≔ above_of_short l s (phi_compare (suc. l) s) (g .fst) in
      (tile_long (nat_add s l) l (phi_compare (suc. (nat_add s l)) l)
         (below_at_image l s (h .fst)),
       tr Nat (x ↦ Legal x l (inflate v)) (nat_add (suc. s) l)
         (suc. (nat_add s l)) (nat_add_suc_left s l)
         (inflate_legal v l (suc. s) (strip_short l s h a) (g .snd)))]]

{` The walk from the origin reads every generation, so the first
fib (n + 2) tiles of the walk are generation n. `}
def generation_legal (n : Nat) : Legal zero. zero. (generation n)
  ≔ match n [
| zero. ↦ (tile_long zero. zero. (phi_compare 1 zero.) one_lt_phi, ())
| suc. n ↦
    inflate_legal (generation n) zero. zero. origin_strip
      (generation_legal n)]

def walk_reads_generation (n : Nat)
  : Id Word (walk_word (fib (suc. (suc. n))) zero. zero.) (generation n)
  ≔ cat Word (walk_word (fib (suc. (suc. n))) zero. zero.)
      (walk_word (length Tile (generation n)) zero. zero.) (generation n)
      (ap (k ↦ walk_word k zero. zero.)
         (inv Nat (length Tile (generation n)) (fib (suc. (suc. n)))
            (generation_length n)))
      (legal_walk (generation n) zero. zero. (generation_legal n))

{` Independent closed calculations: evaluating the comparisons gives the
first 21 and the first 55 tiles of the walk, generations six and eight. `}
def walk_twenty_one : Id Word (walk_word 21 zero. zero.) (generation 6)
  ≔ refl _

def walk_fifty_five : Id Word (walk_word 55 zero. zero.) (generation 8)
  ≔ refl _
