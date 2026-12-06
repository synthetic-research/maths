{` One-dimensional Fibonacci substitution tilings.
   Long and short are symbols; lengths in the golden ratio belong to
   the geometric interpretation, not to the finite word datatype. `}

def Nat : Type ≔ data [ zero. | suc. (_ : Nat) ]

def Word : Type ≔ data [
| nil.
| long. (_ : Word)
| short. (_ : Word)]

def append (u v : Word) : Word ≔ match u [
| nil. ↦ v
| long. w ↦ long. (append w v)
| short. w ↦ short. (append w v)]

{` The substitution L ↦ LS, S ↦ L, extended to finite words. `}
def inflate (w : Word) : Word ≔ match w [
| nil. ↦ nil.
| long. v ↦ long. (short. (inflate v))
| short. v ↦ long. (inflate v)]

{` Substitution is compatible with concatenation, for arbitrary words. `}
def inflate_append (u v : Word)
  : Id Word (inflate (append u v)) (append (inflate u) (inflate v))
  ≔ match u [
| nil. ↦ refl (inflate v)
| long. w ↦ long. (short. (inflate_append w v))
| short. w ↦ long. (inflate_append w v)]

def iterate (n : Nat) (w : Word) : Word ≔ match n [
| zero. ↦ w
| suc. k ↦ inflate (iterate k w)]

def generation (n : Nat) : Word ≔ iterate n (long. nil.)

def gen_one : Id Word (generation 1) (long. (short. nil.))
  ≔ refl _

def gen_two : Id Word (generation 2) (long. (short. (long. nil.)))
  ≔ refl _

def gen_three
  : Id Word (generation 3) (long. (short. (long. (long. (short. nil.)))))
  ≔ refl _

def tile_count (w : Word) : Nat ≔ match w [
| nil. ↦ zero.
| long. v ↦ suc. (tile_count v)
| short. v ↦ suc. (tile_count v)]

def long_count (w : Word) : Nat ≔ match w [
| nil. ↦ zero.
| long. v ↦ suc. (long_count v)
| short. v ↦ long_count v]

def short_count (w : Word) : Nat ≔ match w [
| nil. ↦ zero.
| long. v ↦ short_count v
| short. v ↦ suc. (short_count v)]

{` Each input tile contributes one long tile. Exactly the long input
   tiles contribute a short tile. Both claims hold for every finite word. `}
def longs_after_inflate (w : Word)
  : Id Nat (long_count (inflate w)) (tile_count w)
  ≔ match w [
| nil. ↦ zero.
| long. v ↦ suc. (longs_after_inflate v)
| short. v ↦ suc. (longs_after_inflate v)]

def shorts_after_inflate (w : Word)
  : Id Nat (short_count (inflate w)) (long_count w)
  ≔ match w [
| nil. ↦ zero.
| long. v ↦ suc. (shorts_after_inflate v)
| short. v ↦ shorts_after_inflate v]

def next_long_count (n : Nat)
  : Id Nat (long_count (generation (suc. n))) (tile_count (generation n))
  ≔ longs_after_inflate (generation n)

def next_short_count (n : Nat)
  : Id Nat (short_count (generation (suc. n))) (long_count (generation n))
  ≔ shorts_after_inflate (generation n)

{` A direct recogniser for the forbidden substring SS. `}
def Bool : Type ≔ data [ false. | true. ]

def has_ss (w : Word) : Bool ≔ match w [
| nil. ↦ false.
| long. v ↦ has_ss v
| short. nil. ↦ false.
| short. (long. v) ↦ has_ss v
| short. (short. _) ↦ true.]

{` Prove two properties simultaneously: the inflated word and that word
   preceded by a short tile both avoid SS. The stronger induction
   hypothesis allows the proof to close without inspecting neutral words. `}
def SafeInflation (w : Word) : Type ≔ sig (
  plain : Id Bool (has_ss (inflate w)) false.,
  prefixed : Id Bool (has_ss (short. (inflate w))) false.)

def safe_inflation (w : Word) : SafeInflation w ≔ match w [
| nil. ↦ (refl false., refl false.)
| long. v ↦ (safe_inflation v .prefixed, safe_inflation v .prefixed)
| short. v ↦ (safe_inflation v .plain, safe_inflation v .plain)]

def no_ss_after_inflate (w : Word)
  : Id Bool (has_ss (inflate w)) false.
  ≔ safe_inflation w .plain

def no_ss_in_generation (n : Nat)
  : Id Bool (has_ss (generation n)) false.
  ≔ match n [
| zero. ↦ refl false.
| suc. k ↦ no_ss_after_inflate (generation k)]

{` Independent closed calculations of counts in generation six. `}
def gen_six_long_count : Id Nat (long_count (generation 6)) 13
  ≔ refl _

def gen_six_short_count : Id Nat (short_count (generation 6)) 8
  ≔ refl _

def gen_six_tile_count : Id Nat (tile_count (generation 6)) 21
  ≔ refl _

{` The two count laws above give the incidence matrix once tile count
   is identified with long count plus short count. That arithmetic
   identity, infinite words, and aperiodicity are not claimed here. `}
