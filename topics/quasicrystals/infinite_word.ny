{` The infinite Fibonacci word as a stream, and its self-similarity.

Unfolding the walk of cut_and_project.ny corecursively gives a stream
of tiles, fib_stream. Its prefixes are the generations and its entries
are the letters fib_word. The substitution acts on streams by sigma,
and sigma fixes fib_stream (sigma_fixes_fib_stream). An identification
of streams is a bisimulation, so this equality is a corecursive
definition: from each point of the strip, the substitute of the walk is
the walk from the image point. fib_stream is the only fixed point that
begins with a long tile (fixed_point_unique), the limit of the
generations. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/stream"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"

{` The substitution on streams: each tile is replaced by its image. `}
def sigma (w : Stream Tile) : Stream Tile ≔ sigma_from (w .head) (w .tail)

and sigma_from (t : Tile) (rest : Stream Tile) : Stream Tile ≔ match t [
| long. ↦ [
  | .head ↦ long.
  | .tail ↦ [ .head ↦ short. | .tail ↦ sigma rest ]]
| short. ↦ [ .head ↦ long. | .tail ↦ sigma rest ]]

{` The walk as a stream. The comparison at each point is an argument, so
that the proofs below can match on it. `}
def walk_dec (l s : Nat) (c : Decision l s) : Stream Tile ≔ match c [
| inl. _ ↦ [ .head ↦ long. | .tail ↦ walk_stream (suc. l) s ]
| inr. _ ↦ [ .head ↦ short. | .tail ↦ walk_stream l (suc. s) ]]

and walk_stream (l s : Nat) : Stream Tile
  ≔ walk_dec l s (phi_compare (suc. l) s)

def fib_stream : Stream Tile ≔ walk_stream zero. zero.

{` The prefixes of the walk stream are the words of the walk, so the
prefixes of fib_stream are the generations. `}
def take_walk (k l s : Nat)
  : Id Word (take Tile k (walk_stream l s)) (walk_word k l s)
  ≔ match k [
| zero. ↦ nil.
| suc. k ↦ take_walk_dec k l s (phi_compare (suc. l) s)]

and take_walk_dec (k l s : Nat) (c : Decision l s)
  : Id Word (take Tile (suc. k) (walk_dec l s c))
      (walk_tile k l s (tile_of l s c))
  ≔ match c [
| inl. _ ↦ cons. (refl long.) (take_walk k (suc. l) s)
| inr. _ ↦ cons. (refl short.) (take_walk k l (suc. s))]

def fib_stream_prefix (n : Nat)
  : Id Word (take Tile (fib (suc. (suc. n))) fib_stream) (generation n)
  ≔ cat Word (take Tile (fib (suc. (suc. n))) fib_stream)
      (walk_word (fib (suc. (suc. n))) zero. zero.) (generation n)
      (take_walk (fib (suc. (suc. n))) zero. zero.)
      (walk_reads_generation n)

{` The entries of fib_stream are the letters fib_word. `}
def walk_dec_head (l s : Nat) (c : Decision l s)
  : Id Tile (walk_dec l s c .head) (tile_of l s c)
  ≔ match c [ inl. _ ↦ refl long. | inr. _ ↦ refl short. ]

def walk_dec_tail (l s : Nat) (c : Decision l s)
  : Id (Stream Tile) (walk_dec l s c .tail)
      (walk_stream (move l s (tile_of l s c) .fst)
         (move l s (tile_of l s c) .snd))
  ≔ match c [
| inl. _ ↦ refl (walk_stream (suc. l) s)
| inr. _ ↦ refl (walk_stream l (suc. s))]

def nth_walk (k j : Nat)
  : Id Tile
      (nth Tile (walk_stream (walk_point j .fst) (walk_point j .snd)) k)
      (fib_word (nat_add j k))
  ≔ match k [
| zero. ↦
    walk_dec_head (walk_point j .fst) (walk_point j .snd)
      (phi_compare (suc. (walk_point j .fst)) (walk_point j .snd))
| suc. k ↦ calc
    nth Tile (walk_stream (walk_point j .fst) (walk_point j .snd) .tail) k
    = nth Tile
        (walk_stream (walk_point (suc. j) .fst) (walk_point (suc. j) .snd))
        k
        by ap (w ↦ nth Tile w k)
             (walk_dec_tail (walk_point j .fst) (walk_point j .snd)
                (phi_compare (suc. (walk_point j .fst)) (walk_point j .snd)))
    = fib_word (nat_add (suc. j) k)
        by nth_walk k (suc. j)
    = fib_word (suc. (nat_add j k))
        by ap fib_word (nat_add_suc_left j k) ∎]

def nth_fib_stream (k : Nat) : Id Tile (nth Tile fib_stream k) (fib_word k)
  ≔ cat Tile (nth Tile fib_stream k) (fib_word (nat_add zero. k))
      (fib_word k) (nth_walk k zero.) (ap fib_word (nat_add_zero_left k))

{` Self-similarity. The decision at the image (s + l, l) of a point of the
strip is a long step, and after a long step from (l, s) the image is
followed by a short step. `}
def image_long (l s : Nat) (h : Strip l s) (a : Nat)
  (e : Id Nat a (nat_add s l))
  : BelowPhi (suc. a) (suc. l)
  ≔ tr Nat (x ↦ BelowPhi (suc. x) (suc. l)) (nat_add s l) a
      (inv Nat a (nat_add s l) e) (below_at_image l s (h .fst))

def image_then_short (l s : Nat) (a : Nat) (e : Id Nat a (nat_add s l))
  (b : BelowPhi (suc. l) (suc. s))
  : AbovePhi (suc. (suc. a)) (suc. l)
  ≔ tr Nat (x ↦ AbovePhi (suc. (suc. x)) (suc. l)) (nat_add s l) a
      (inv Nat a (nat_add s l) e) (above_after_image l s b)

{` The bisimulation: the substitute of the walk from (l, s) is the walk
from (a, l), where a = s + l. Each corecursive call is the whole value
of the field tail, so the definition is guarded; the identification e
lets the call move on without transporting it. `}
def sigma_walk (l s : Nat) (h : Strip l s) (a : Nat)
  (e : Id Nat a (nat_add s l)) (c : Decision l s) (c' : Decision a l)
  : Id (Stream Tile) (sigma (walk_dec l s c)) (walk_dec a l c')
  ≔ match c [
| inl. b ↦ match c' [
  | inl. _ ↦ [
    | .head ↦ refl long.
    | .tail ↦ sigma_walk_short l s h a e b (phi_compare (suc. (suc. a)) l)]
  | inr. ab' ↦
      absurd
        (Id (Stream Tile) (sigma (walk_dec l s (inl. b)))
           (walk_dec a l (inr. ab')))
        (phi_lt_asym (suc. a, zero.) (zero., suc. l) (image_long l s h a e)
           ab')]
| inr. ab ↦ match c' [
  | inl. _ ↦ [
    | .head ↦ refl long.
    | .tail ↦
        sigma_walk l (suc. s) (strip_short l s h ab) (suc. a)
          (cat Nat (suc. a) (suc. (nat_add s l)) (nat_add (suc. s) l)
             (suc. e)
             (inv Nat (nat_add (suc. s) l) (suc. (nat_add s l))
                (nat_add_suc_left s l))) (phi_compare (suc. l) (suc. s))
          (phi_compare (suc. (suc. a)) l)]
  | inr. ab' ↦
      absurd
        (Id (Stream Tile) (sigma (walk_dec l s (inr. ab)))
           (walk_dec a l (inr. ab')))
        (phi_lt_asym (suc. a, zero.) (zero., suc. l) (image_long l s h a e)
           ab')]]

and sigma_walk_short (l s : Nat) (h : Strip l s) (a : Nat)
  (e : Id Nat a (nat_add s l)) (b : BelowPhi (suc. l) (suc. s))
  (c : Decision (suc. a) l)
  : Id (Stream Tile) (sigma (walk_dec l s (inl. b)) .tail)
      (walk_dec (suc. a) l c)
  ≔ match c [
| inl. b' ↦
    absurd
      (Id (Stream Tile) (sigma (walk_dec l s (inl. b)) .tail)
         (walk_dec (suc. a) l (inl. b')))
      (phi_lt_asym (suc. (suc. a), zero.) (zero., suc. l) b'
         (image_then_short l s a e b))
| inr. _ ↦ [
  | .head ↦ refl short.
  | .tail ↦
      sigma_walk (suc. l) s (strip_long l s h b) (suc. a) (suc. e)
        (phi_compare (suc. (suc. l)) s)
        (phi_compare (suc. (suc. a)) (suc. l))]]

def sigma_fixes_fib_stream : Id (Stream Tile) (sigma fib_stream) fib_stream
  ≔ sigma_walk zero. zero. origin_strip zero. (refl (zero. : Nat))
      (phi_compare 1 zero.) (phi_compare 1 zero.)

{` Independent closed calculations: the first 21 entries of the stream
are generation six, and sigma fixes the first 55. `}
def fib_stream_twenty_one
  : Id Word (take Tile 21 fib_stream) (generation 6)
  ≔ refl _

def sigma_fifty_five
  : Id Word (take Tile 55 (sigma fib_stream)) (take Tile 55 fib_stream)
  ≔ refl _

def fib_stream_head : Id Tile (fib_stream .head) long.
  ≔ cat Tile (fib_stream .head) (next_tile zero. zero.) long.
      (walk_dec_head zero. zero. (phi_compare 1 zero.))
      (tile_long zero. zero. (phi_compare 1 zero.) one_lt_phi)

{` Uniqueness. If a word is a prefix of a stream, its substitute is a
prefix of the substituted stream. So a fixed point of sigma that begins
with a long tile begins with every generation, and two such fixed points
agree on every prefix. `}
def sigma_from_prefix (t : Tile) (rest : Stream Tile) (u : Word)
  (ih : Id Word (take Tile (length Tile (inflate u)) (sigma rest))
          (inflate u))
  : Id Word
      (take Tile (length Tile (inflate (cons. t u))) (sigma_from t rest))
      (inflate (cons. t u))
  ≔ match t [
| long. ↦ cons. (refl long.) (cons. (refl short.) ih)
| short. ↦ cons. (refl long.) ih]

def sigma_prefix (u : Word) (v : Stream Tile)
  (h : Id Word (take Tile (length Tile u) v) u)
  : Id Word (take Tile (length Tile (inflate u)) (sigma v)) (inflate u)
  ≔ match u [
| nil. ↦ nil.
| cons. t u ↦
    tr Tile
      (x ↦
       Id Word
         (take Tile (length Tile (inflate (cons. t u)))
            (sigma_from x (v .tail))) (inflate (cons. t u))) t (v .head)
      (inv Tile (v .head) t (ap (list_head Tile t) h))
      (sigma_from_prefix t (v .tail) u
         (sigma_prefix u (v .tail) (ap (list_tail Tile) h)))]

def fixed_prefix (v : Stream Tile) (fix : Id (Stream Tile) (sigma v) v)
  (start : Id Tile (v .head) long.) (n : Nat)
  : Id Word (take Tile (length Tile (generation n)) v) (generation n)
  ≔ match n [
| zero. ↦ cons. start nil.
| suc. n ↦
    cat Word (take Tile (length Tile (generation (suc. n))) v)
      (take Tile (length Tile (generation (suc. n))) (sigma v))
      (generation (suc. n))
      (ap (w ↦ take Tile (length Tile (generation (suc. n))) w)
         (inv (Stream Tile) (sigma v) v fix))
      (sigma_prefix (generation n) v (fixed_prefix v fix start n))]

def fixed_point_unique (v : Stream Tile)
  (fix : Id (Stream Tile) (sigma v) v) (start : Id Tile (v .head) long.)
  : Id (Stream Tile) v fib_stream
  ≔ stream_ext Tile v fib_stream
      (k ↦
       let m ≔ length Tile (generation k) in
       let le : Le k m
         ≔ le_from_id_upper k (fib (suc. (suc. k))) m
             (inv Nat m (fib (suc. (suc. k))) (generation_length k))
             (le_trans k (suc. k) (fib (suc. (suc. k))) (le_suc k)
                (fib_gt k)) in
       calc
         take Tile k v
         = list_take Tile k (take Tile m v)
             by ← take_take Tile k m v le
         = list_take Tile k (generation k)
             by ap (list_take Tile k) (fixed_prefix v fix start k)
         = list_take Tile k (take Tile m fib_stream)
             by ← ap (list_take Tile k)
                    (fixed_prefix fib_stream sigma_fixes_fib_stream
                       fib_stream_head k)
         = take Tile k fib_stream
             by take_take Tile k m fib_stream le ∎)
