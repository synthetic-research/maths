{` The Morse–Hedlund theorem: a one-sided infinite word that is not
eventually periodic, or a two-sided one that is not periodic, has at
least n + 1 factors of each length n. With complexity.ny this shows
that the Fibonacci word, which has exactly n + 1, is as simple as a word
without an eventual period can be.

The word is a map w from the natural numbers to an alphabet with
decidable equality, and its factors of length n are its windows of
length n. The statement is constructive: a list that contains every
window of length n has at least n + 1 entries (morse_hedlund). The list
need not be free of repetition, and need not consist of factors only.

The proof is the classical one, carried out under double negation,
which suffices because its conclusion is a decidable inequality.
Suppose the list L has at most n entries.

- Among the windows of length n at the positions 0, …, n, two are equal,
at positions b and b + d + 1 (repeat_nn): n + 1 distinct windows in
a list of at most n entries would contradict the pigeonhole principle
(nodup_length).
- Then for each m ≤ n some window u of length m is right special: u x
and u y are factors for letters x ≠ y (special_nn). Otherwise every
window of length m determines the letter after it, and since the
windows at b and b + d + 1 agree, so do all later ones: the word
would be periodic with period d + 1 from b on (det_periodic).
- A list of distinct factors of length m extends to one of length
m + 1 with one more entry, by extending each factor once and the right
special factor twice (extend). Starting from the empty word, this
gives n + 1 distinct factors of length n (distinct_nn), all in L: the
pigeonhole principle again.

The exploration cites the theorem for two-sided words, maps from the
integers, and periods (morse_hedlund_two_sided). The halves of a
two-sided word without a period may still be eventually periodic, as in
… a a a b a a a …, so the one-sided theorem does not apply to them, but
its proof adapts. Read from −K, a two-sided word is a one-sided word, its
view from −K, whose windows are windows of the two-sided word. Suppose
again that a list L with at most n entries contains every window of
length n.

- If no window of length m ≤ n is right special, each view repeats a
window of length n by position n, found by search rather than under
double negation (get_rep). So each view is periodic from n on, with a
period p ≤ n and hence with period n!. Every integer lies n or more to
the right of some −K, so the two-sided word has period n!
(det_periodic2).
- So without a period there is a right special factor of each length
m < n, each in some view, and moving views to the left puts them all in
one view (specials_nn). The extension above then gives n + 1 distinct
factors of length n in that view (distinct_of).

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
import "../../lib/golden"
import "../../lib/int"
import "fibonacci"
import "cut_and_project"
import "complexity"
import "aperiodicity"
import "recurrence"
import "model_set"

def DecEq (A : Type) : Type ≔ (x y : A) → Sum (Id A x y) (Not (Id A x y))

{` The window of length m at position i. `}
def window (A : Type) (w : Nat → A) (i m : Nat) : List A ≔ match m [
| zero. ↦ nil.
| suc. m ↦ cons. (w i) (window A w (suc. i) m)]

def window_length (A : Type) (w : Nat → A) (i m : Nat)
  : Id Nat (length A (window A w i m)) m
  ≔ match m [
| zero. ↦ zero.
| suc. m ↦ suc. (window_length A w (suc. i) m)]

def window_snoc (A : Type) (w : Nat → A) (i m : Nat)
  : Id (List A) (window A w i (suc. m))
      (snoc A (window A w i m) (w (nat_add i m)))
  ≔ match m [
| zero. ↦ refl (window A w i 1)
| suc. m ↦
    cons. (refl (w i))
      (cat (List A) (window A w (suc. i) (suc. m))
         (snoc A (window A w (suc. i) m) (w (nat_add (suc. i) m)))
         (snoc A (window A w (suc. i) m) (w (suc. (nat_add i m))))
         (window_snoc A w (suc. i) m)
         (ap (x ↦ snoc A (window A w (suc. i) m) (w x))
            (nat_add_suc_left i m)))]

{` Equal windows followed by equal letters give equal longer windows. `}
def window_ext (A : Type) (w : Nat → A) (a b m : Nat)
  (e : Id (List A) (window A w a m) (window A w b m))
  (x : Id A (w (nat_add a m)) (w (nat_add b m)))
  : Id (List A) (window A w a (suc. m)) (window A w b (suc. m))
  ≔ cat (List A) (window A w a (suc. m))
      (snoc A (window A w a m) (w (nat_add a m))) (window A w b (suc. m))
      (window_snoc A w a m)
      (cat (List A) (snoc A (window A w a m) (w (nat_add a m)))
         (snoc A (window A w b m) (w (nat_add b m)))
         (window A w b (suc. m)) (refl (snoc A) e x)
         (inv (List A) (window A w b (suc. m))
            (snoc A (window A w b m) (w (nat_add b m)))
            (window_snoc A w b m)))

{` The windows of length m are the prefixes of those of length n ≥ m. `}
def window_take (A : Type) (w : Nat → A) (i n m : Nat) (h : Le m n)
  : Id (List A) (list_take A m (window A w i n)) (window A w i m)
  ≔ match m [
| zero. ↦ nil.
| suc. m ↦ match n [
  | zero. ↦ match h [ ]
  | suc. n ↦ cons. (refl (w i)) (window_take A w (suc. i) n m h)]]

def shorten (A : Type) (w : Nat → A) (a b n m : Nat) (h : Le m n)
  (e : Id (List A) (window A w a n) (window A w b n))
  : Id (List A) (window A w a m) (window A w b m)
  ≔ cat (List A) (window A w a m) (list_take A m (window A w a n))
      (window A w b m)
      (inv (List A) (list_take A m (window A w a n)) (window A w a m)
         (window_take A w a n m h))
      (cat (List A) (list_take A m (window A w a n))
         (list_take A m (window A w b n)) (window A w b m)
         (ap (list_take A m) e) (window_take A w b n m h))

{` Windows that agree letter by letter are equal (window_pointwise), and
equal windows agree letter by letter (window_letter), so equal windows
have equal windows inside them (window_sub). `}
def window_pointwise (A : Type) (u v : Nat → A) (a b n : Nat)
  (e : (q : Nat) → Le (suc. q) n → Id A (u (nat_add a q)) (v (nat_add b q)))
  : Id (List A) (window A u a n) (window A v b n)
  ≔ match n [
| zero. ↦ nil.
| suc. n ↦
    cons. (e zero. ())
      (window_pointwise A u v (suc. a) (suc. b) n
         (q h ↦
          calc
            u (nat_add (suc. a) q)
            = u (suc. (nat_add a q))
                by ap u (nat_add_suc_left a q)
            = v (suc. (nat_add b q))
                by e (suc. q) h
            = v (nat_add (suc. b) q)
                by ← ap v (nat_add_suc_left b q) ∎))]

def window_letter (A : Type) (u v : Nat → A) (a b n : Nat)
  (e : Id (List A) (window A u a n) (window A v b n)) (q : Nat)
  (h : Le (suc. q) n)
  : Id A (u (nat_add a q)) (v (nat_add b q))
  ≔ match n [
| zero. ↦ match h [ ]
| suc. n ↦ match q [
  | zero. ↦ ap (list_head A (u a)) e
  | suc. q ↦ calc
      u (suc. (nat_add a q))
      = u (nat_add (suc. a) q)
          by ← ap u (nat_add_suc_left a q)
      = v (nat_add (suc. b) q)
          by window_letter A u v (suc. a) (suc. b) n (ap (list_tail A) e) q
               h
      = v (suc. (nat_add b q))
          by ap v (nat_add_suc_left b q) ∎]]

def window_sub (A : Type) (u v : Nat → A) (a b n : Nat)
  (e : Id (List A) (window A u a n) (window A v b n)) (i m : Nat)
  (h : Le (nat_add i m) n)
  : Id (List A) (window A u (nat_add a i) m) (window A v (nat_add b i) m)
  ≔ window_pointwise A u v (nat_add a i) (nat_add b i) m
      (q k ↦
       calc
         u (nat_add (nat_add a i) q)
         = u (nat_add a (nat_add i q))
             by ap u (nat_add_assoc a i q)
         = v (nat_add b (nat_add i q))
             by window_letter A u v a b n e (nat_add i q)
                  (le_trans (suc. (nat_add i q)) (nat_add i m) n
                     (add_le_add_left (suc. q) m i k) h)
         = v (nat_add (nat_add b i) q)
             by ← ap v (nat_add_assoc b i q) ∎)

{` Eventual periods. If every window of length m determines the letter
after it, two equal windows make the word eventually periodic. `}
def Periodic (A : Type) (w : Nat → A) (p N : Nat) : Type
  ≔ (n : Nat) → Le N n → Id A (w (nat_add p n)) (w n)

def Determined (A : Type) (w : Nat → A) (m : Nat) : Type
  ≔ (a b : Nat) → Id (List A) (window A w a m) (window A w b m)
    → Id A (w (nat_add a m)) (w (nat_add b m))

def le_zero_id (i : Nat) (h : Le i zero.) : Id Nat i zero. ≔ match i [
| zero. ↦ zero.
| suc. _ ↦ match h [ ]]

def windows_from (A : Type) (w : Nat → A) (m : Nat)
  (det : Determined A w m) (P i : Nat)
  (e : Id (List A) (window A w (nat_add P i) m) (window A w i m)) (n : Nat)
  (h : Le i n)
  : Id (List A) (window A w (nat_add P n) m) (window A w n m)
  ≔ match n [
| zero. ↦
    tr Nat (x ↦ Id (List A) (window A w (nat_add P x) m) (window A w x m))
      i zero. (le_zero_id i h) e
| suc. n ↦ match le_dec i n [
  | inl. le ↦
      let ih ≔ windows_from A w m det P i e n le in
      ap (list_tail A)
        (window_ext A w (nat_add P n) n m ih (det (nat_add P n) n ih))
  | inr. nle ↦
      tr Nat
        (x ↦ Id (List A) (window A w (nat_add P x) m) (window A w x m)) i
        (suc. n) (le_antisym i (suc. n) h (lt_from_not_le i n nle)) e]]

def det_periodic (A : Type) (w : Nat → A) (m : Nat)
  (det : Determined A w m) (P i : Nat)
  (e : Id (List A) (window A w (nat_add P i) m) (window A w i m))
  : Periodic A w P i
  ≔ n h ↦
  let ih ≔ windows_from A w m det P i e n h in
  ap (list_head A (w n))
    (window_ext A w (nat_add P n) n m ih (det (nat_add P n) n ih))

{` Right special factors: a window u of length m that occurs followed by
two different letters. `}
def Special (A : Type) (w : Nat → A) (m : Nat) : Type ≔ sig (
  i : Nat,
  j : Nat,
  same : Id (List A) (window A w i m) (window A w j m),
  apart : Not (Id A (w (nat_add i m)) (w (nat_add j m))) )

def det_of_no_special (A : Type) (dec : DecEq A) (w : Nat → A) (m : Nat)
  (no : Not (Special A w m))
  : Determined A w m
  ≔ a b e ↦ match dec (w (nat_add a m)) (w (nat_add b m)) [
| inl. p ↦ p
| inr. q ↦
    absurd (Id A (w (nat_add a m)) (w (nat_add b m)))
      (no (i ≔ a, j ≔ b, same ≔ e, apart ≔ q))]

{` The pigeonhole principle: a list without repetition whose entries all
lie in L is no longer than L. `}
def remove (B : Type) (dec : DecEq B) (x : B) (L : List B) : List B
  ≔ match L [ nil. ↦ nil. | cons. y L ↦ remove_at B dec x y L (dec x y) ]

and remove_at (B : Type) (dec : DecEq B) (x y : B) (L : List B)
  (d : Sum (Id B x y) (Not (Id B x y)))
  : List B
  ≔ match d [ inl. _ ↦ L | inr. _ ↦ cons. y (remove B dec x L) ]

def length_remove (B : Type) (dec : DecEq B) (x : B) (L : List B)
  (m : Elem B x L)
  : Id Nat (suc. (length B (remove B dec x L))) (length B L)
  ≔ match L [
| nil. ↦ match m [ ]
| cons. y L ↦ length_remove_at B dec x y L (dec x y) m]

and length_remove_at (B : Type) (dec : DecEq B) (x y : B) (L : List B)
  (d : Sum (Id B x y) (Not (Id B x y))) (m : Elem B x (cons. y L))
  : Id Nat (suc. (length B (remove_at B dec x y L d)))
      (length B (cons. y L))
  ≔ match d [
| inl. _ ↦ refl (length B (cons. y L))
| inr. ne ↦ match m [
  | inl. p ↦
      absurd
        (Id Nat (suc. (suc. (length B (remove B dec x L))))
           (suc. (length B L))) (ne p)
  | inr. m ↦ suc. (length_remove B dec x L m)]]

def elem_remove (B : Type) (dec : DecEq B) (x y : B) (L : List B)
  (m : Elem B y L) (ne : Not (Id B y x))
  : Elem B y (remove B dec x L)
  ≔ match L [
| nil. ↦ m
| cons. z L ↦ elem_remove_at B dec x y z L (dec x z) m ne]

and elem_remove_at (B : Type) (dec : DecEq B) (x y z : B) (L : List B)
  (d : Sum (Id B x z) (Not (Id B x z))) (m : Elem B y (cons. z L))
  (ne : Not (Id B y x))
  : Elem B y (remove_at B dec x z L d)
  ≔ match d [
| inl. p ↦ match m [
  | inl. q ↦ absurd (Elem B y L) (ne (cat B y z x q (inv B x z p)))
  | inr. m ↦ m]
| inr. _ ↦ match m [
  | inl. q ↦ inl. q
  | inr. m ↦ inr. (elem_remove B dec x y L m ne)]]

def All (B : Type) (P : B → Type) (u : List B) : Type ≔ match u [
| nil. ↦ Unit
| cons. x u ↦ Prod (P x) (All B P u)]

def all_remove (B : Type) (dec : DecEq B) (x : B) (L u : List B)
  (notin : Not (Elem B x u)) (all : All B (y ↦ Elem B y L) u)
  : All B (y ↦ Elem B y (remove B dec x L)) u
  ≔ match u [
| nil. ↦ ()
| cons. y u ↦ (
    elem_remove B dec x y L (all .fst) (p ↦ notin (inl. (inv B y x p))),
    all_remove B dec x L u (m ↦ notin (inr. m)) (all .snd))]

def nodup_length (B : Type) (dec : DecEq B) (u L : List B) (nd : NoDup B u)
  (all : All B (y ↦ Elem B y L) u)
  : Le (length B u) (length B L)
  ≔ match u [
| nil. ↦ ()
| cons. x u ↦
    le_from_id_upper (suc. (length B u))
      (suc. (length B (remove B dec x L))) (length B L)
      (length_remove B dec x L (all .fst))
      (nodup_length B dec u (remove B dec x L) (nd .snd)
         (all_remove B dec x L u (nd .fst) (all .snd)))]

def not_suc_le (n : Nat) (h : Le (suc. n) n) : Empty ≔ match n [
| zero. ↦ h
| suc. n ↦ not_suc_le n h]

{` Lists of positions with distinct windows. `}
def windows (A : Type) (w : Nat → A) (m : Nat) (ps : List Nat)
  : List (List A)
  ≔ list_map Nat (List A) (i ↦ window A w i m) ps

def Distinct (A : Type) (w : Nat → A) (m : Nat) : Type ≔ sig (
  pos : List Nat,
  len : Id Nat (length Nat pos) (suc. m),
  nodup : NoDup (List A) (windows A w m pos) )

def distinct_zero (A : Type) (w : Nat → A) : Distinct A w zero. ≔ (
  pos ≔ cons. zero. nil.,
  len ≔ suc. zero.,
  nodup ≔ (e ↦ e, ()))

{` Extending each position once, and the right special factor twice. `}
def ext_pos (A : Type) (w : Nat → A) (m : Nat) (s : Special A w m)
  (p : Nat)
  (d : Sum (Id (List A) (window A w p m) (window A w (s .i) m))
         (Not (Id (List A) (window A w p m) (window A w (s .i) m))))
  : Nat
  ≔ match d [ inl. _ ↦ s .i | inr. _ ↦ p ]

def ext_of (A : Type) (dec : DecEq A) (w : Nat → A) (m : Nat)
  (s : Special A w m) (p : Nat)
  : Nat
  ≔ ext_pos A w m s p
      (list_dec A dec (window A w p m) (window A w (s .i) m))

def ext_window (A : Type) (w : Nat → A) (m : Nat) (s : Special A w m)
  (p : Nat)
  (d : Sum (Id (List A) (window A w p m) (window A w (s .i) m))
         (Not (Id (List A) (window A w p m) (window A w (s .i) m))))
  : Pair A
      (x ↦
       Id (List A) (window A w (ext_pos A w m s p d) (suc. m))
         (snoc A (window A w p m) x))
  ≔ match d [
| inl. q ↦ (
    w (nat_add (s .i) m),
    cat (List A) (window A w (s .i) (suc. m))
      (snoc A (window A w (s .i) m) (w (nat_add (s .i) m)))
      (snoc A (window A w p m) (w (nat_add (s .i) m)))
      (window_snoc A w (s .i) m)
      (ap (u ↦ snoc A u (w (nat_add (s .i) m)))
         (inv (List A) (window A w p m) (window A w (s .i) m) q)))
| inr. _ ↦ (w (nat_add p m), window_snoc A w p m)]

def ext_inj (A : Type) (dec : DecEq A) (w : Nat → A) (m : Nat)
  (s : Special A w m) (p q : Nat)
  (e : Id (List A) (window A w (ext_of A dec w m s p) (suc. m))
         (window A w (ext_of A dec w m s q) (suc. m)))
  : Id (List A) (window A w p m) (window A w q m)
  ≔
  let a
    ≔ ext_window A w m s p
        (list_dec A dec (window A w p m) (window A w (s .i) m)) in
  let b
    ≔ ext_window A w m s q
        (list_dec A dec (window A w q m) (window A w (s .i) m)) in
  snoc_injective A (window A w p m) (window A w q m) (a .fst) (b .fst)
    (cat (List A) (snoc A (window A w p m) (a .fst))
       (window A w (ext_of A dec w m s p) (suc. m))
       (snoc A (window A w q m) (b .fst))
       (inv (List A) (window A w (ext_of A dec w m s p) (suc. m))
          (snoc A (window A w p m) (a .fst)) (a .snd))
       (cat (List A) (window A w (ext_of A dec w m s p) (suc. m))
          (window A w (ext_of A dec w m s q) (suc. m))
          (snoc A (window A w q m) (b .fst)) e (b .snd))) .fst

def extra_not_ext (A : Type) (w : Nat → A) (m : Nat) (s : Special A w m)
  (p : Nat)
  (d : Sum (Id (List A) (window A w p m) (window A w (s .i) m))
         (Not (Id (List A) (window A w p m) (window A w (s .i) m))))
  (e : Id (List A) (window A w (s .j) (suc. m))
         (window A w (ext_pos A w m s p d) (suc. m)))
  : Empty
  ≔ match d [
| inl. _ ↦
    let r
      ≔ snoc_injective A (window A w (s .j) m) (window A w (s .i) m)
          (w (nat_add (s .j) m)) (w (nat_add (s .i) m))
          (cat (List A)
             (snoc A (window A w (s .j) m) (w (nat_add (s .j) m)))
             (window A w (s .j) (suc. m))
             (snoc A (window A w (s .i) m) (w (nat_add (s .i) m)))
             (inv (List A) (window A w (s .j) (suc. m))
                (snoc A (window A w (s .j) m) (w (nat_add (s .j) m)))
                (window_snoc A w (s .j) m))
             (cat (List A) (window A w (s .j) (suc. m))
                (window A w (s .i) (suc. m))
                (snoc A (window A w (s .i) m) (w (nat_add (s .i) m))) e
                (window_snoc A w (s .i) m))) in
    s .apart (inv A (w (nat_add (s .j) m)) (w (nat_add (s .i) m)) (r .snd))
| inr. nq ↦
    let r
      ≔ snoc_injective A (window A w (s .j) m) (window A w p m)
          (w (nat_add (s .j) m)) (w (nat_add p m))
          (cat (List A)
             (snoc A (window A w (s .j) m) (w (nat_add (s .j) m)))
             (window A w (s .j) (suc. m))
             (snoc A (window A w p m) (w (nat_add p m)))
             (inv (List A) (window A w (s .j) (suc. m))
                (snoc A (window A w (s .j) m) (w (nat_add (s .j) m)))
                (window_snoc A w (s .j) m))
             (cat (List A) (window A w (s .j) (suc. m))
                (window A w p (suc. m))
                (snoc A (window A w p m) (w (nat_add p m))) e
                (window_snoc A w p m))) in
    nq
      (inv (List A) (window A w (s .i) m) (window A w p m)
         (cat (List A) (window A w (s .i) m) (window A w (s .j) m)
            (window A w p m) (s .same) (r .fst)))]

def extra_fresh (A : Type) (dec : DecEq A) (w : Nat → A) (m : Nat)
  (s : Special A w m) (ps : List Nat)
  (el : Elem (List A) (window A w (s .j) (suc. m))
          (windows A w (suc. m) (list_map Nat Nat (ext_of A dec w m s) ps)))
  : Empty
  ≔ match ps [
| nil. ↦ el
| cons. p ps ↦ match el [
  | inl. e ↦
      extra_not_ext A w m s p
        (list_dec A dec (window A w p m) (window A w (s .i) m)) e
  | inr. el ↦ extra_fresh A dec w m s ps el]]

def nodup_ext (A : Type) (dec : DecEq A) (w : Nat → A) (m : Nat)
  (s : Special A w m) (ps : List Nat)
  (h : NoDup (List A) (windows A w m ps))
  : NoDup (List A)
      (windows A w (suc. m) (list_map Nat Nat (ext_of A dec w m s) ps))
  ≔ tr (List (List A)) (NoDup (List A))
      (list_map Nat (List A)
         (x ↦ window A w (ext_of A dec w m s x) (suc. m)) ps)
      (windows A w (suc. m) (list_map Nat Nat (ext_of A dec w m s) ps))
      (inv (List (List A))
         (windows A w (suc. m) (list_map Nat Nat (ext_of A dec w m s) ps))
         (list_map Nat (List A)
            (x ↦ window A w (ext_of A dec w m s x) (suc. m)) ps)
         (map_map Nat Nat (List A) (ext_of A dec w m s)
            (i ↦ window A w i (suc. m)) ps))
      (nodup_map_reflect Nat (List A) (List A) (i ↦ window A w i m)
         (x ↦ window A w (ext_of A dec w m s x) (suc. m))
         (ext_inj A dec w m s) ps h)

def extend (A : Type) (dec : DecEq A) (w : Nat → A) (m : Nat)
  (D : Distinct A w m) (s : Special A w m)
  : Distinct A w (suc. m)
  ≔ (
  pos ≔ cons. (s .j) (list_map Nat Nat (ext_of A dec w m s) (D .pos)),
  len ≔
    suc.
      (cat Nat
         (length Nat (list_map Nat Nat (ext_of A dec w m s) (D .pos)))
         (length Nat (D .pos)) (suc. m)
         (length_map Nat Nat (ext_of A dec w m s) (D .pos)) (D .len)),
  nodup ≔ (
    el ↦ extra_fresh A dec w m s (D .pos) el,
    nodup_ext A dec w m s (D .pos) (D .nodup)))

{` Double negation. `}
def NN (X : Type) : Type ≔ (X → Empty) → Empty

{` Two equal windows of length n. `}
def Repeat (A : Type) (w : Nat → A) (n : Nat) : Type ≔ sig (
  start : Nat,
  gap : Nat,
  same : Id (List A) (window A w (nat_add (suc. gap) start) n)
           (window A w start n) )

def le_split (m n : Nat) (h : Le m n)
  : Pair Nat (d ↦ Id Nat (nat_add d m) n)
  ≔ match m [
| zero. ↦ (n, refl n)
| suc. m ↦ match n [
  | zero. ↦ match h [ ]
  | suc. n ↦
      let r ≔ le_split m n h in
      (r .fst, suc. (r .snd))]]

def repeat_at (A : Type) (w : Nat → A) (n a b : Nat) (lt : Le (suc. b) a)
  (e : Id (List A) (window A w a n) (window A w b n))
  : Repeat A w n
  ≔
  let d ≔ le_split (suc. b) a lt in
  (start ≔ b,
   gap ≔ d .fst,
   same ≔
     tr Nat (x ↦ Id (List A) (window A w x n) (window A w b n)) a
       (nat_add (suc. (d .fst)) b)
       (cat Nat a (suc. (nat_add (d .fst) b)) (nat_add (suc. (d .fst)) b)
          (inv Nat (suc. (nat_add (d .fst) b)) a (d .snd))
          (inv Nat (nat_add (suc. (d .fst)) b) (suc. (nat_add (d .fst) b))
             (nat_add_suc_left (d .fst) b))) e)

def upto (K : Nat) : List Nat ≔ match K [
| zero. ↦ cons. zero. nil.
| suc. K ↦ cons. (suc. K) (upto K)]

def length_upto (K : Nat) : Id Nat (length Nat (upto K)) (suc. K)
  ≔ match K [ zero. ↦ suc. zero. | suc. K ↦ suc. (length_upto K) ]

def not_in_upto (A : Type) (w : Nat → A) (n : Nat)
  (norep : Not (Repeat A w n)) (a K : Nat) (lt : Le (suc. K) a)
  (el : Elem (List A) (window A w a n) (windows A w n (upto K)))
  : Empty
  ≔ match K [
| zero. ↦ match el [
  | inl. e ↦ norep (repeat_at A w n a zero. lt e)
  | inr. el ↦ el]
| suc. K ↦ match el [
  | inl. e ↦ norep (repeat_at A w n a (suc. K) lt e)
  | inr. el ↦
      not_in_upto A w n norep a K
        (le_trans (suc. K) (suc. (suc. K)) a (le_suc (suc. K)) lt) el]]

def nodup_upto (A : Type) (w : Nat → A) (n : Nat)
  (norep : Not (Repeat A w n)) (K : Nat)
  : NoDup (List A) (windows A w n (upto K))
  ≔ match K [
| zero. ↦ (e ↦ e, ())
| suc. K ↦ (
    el ↦ not_in_upto A w n norep (suc. K) K (le_refl (suc. K)) el,
    nodup_upto A w n norep K)]

{` A covering list with at most n entries leaves no room for n + 1
distinct windows. `}
def all_cover (A : Type) (w : Nat → A) (n : Nat) (L : List (List A))
  (cover : (i : Nat) → Elem (List A) (window A w i n) L) (ps : List Nat)
  : All (List A) (y ↦ Elem (List A) y L) (windows A w n ps)
  ≔ match ps [
| nil. ↦ ()
| cons. i ps ↦ (cover i, all_cover A w n L cover ps)]

def too_many (A : Type) (dec : DecEq A) (w : Nat → A) (n : Nat)
  (L : List (List A))
  (cover : (i : Nat) → Elem (List A) (window A w i n) L)
  (short : Le (length (List A) L) n) (ps : List Nat)
  (len : Id Nat (length Nat ps) (suc. n))
  (nd : NoDup (List A) (windows A w n ps))
  : Empty
  ≔
  let big : Le (length (List A) (windows A w n ps)) (length (List A) L)
    ≔ nodup_length (List A) (list_dec A dec) (windows A w n ps) L nd
        (all_cover A w n L cover ps) in
  not_suc_le n
    (le_trans (suc. n) (length (List A) L) n
       (le_from_id (length (List A) (windows A w n ps)) (suc. n)
          (length (List A) L)
          (cat Nat (length (List A) (windows A w n ps)) (length Nat ps)
             (suc. n) (length_map Nat (List A) (i ↦ window A w i n) ps) len)
          big) short)

def repeat_nn (A : Type) (dec : DecEq A) (w : Nat → A) (n : Nat)
  (L : List (List A))
  (cover : (i : Nat) → Elem (List A) (window A w i n) L)
  (short : Le (length (List A) L) n)
  : NN (Repeat A w n)
  ≔ norep ↦
    too_many A dec w n L cover short (upto n) (length_upto n)
      (nodup_upto A w n norep n)

{` Without an eventual period, a repeated window forces a right special
factor of every length m ≤ n. `}
def special_nn (A : Type) (dec : DecEq A) (w : Nat → A)
  (aper : (p N : Nat) → Periodic A w (suc. p) N → Empty) (n : Nat)
  (r : Repeat A w n) (m : Nat) (h : Le m n)
  : NN (Special A w m)
  ≔ no ↦
    aper (r .gap) (r .start)
      (det_periodic A w m (det_of_no_special A dec w m no) (suc. (r .gap))
         (r .start)
         (shorten A w (nat_add (suc. (r .gap)) (r .start)) (r .start) n m h
            (r .same)))

def distinct_nn (A : Type) (dec : DecEq A) (w : Nat → A)
  (aper : (p N : Nat) → Periodic A w (suc. p) N → Empty) (n : Nat)
  (r : Repeat A w n) (m : Nat) (h : Le m n)
  : NN (Distinct A w m)
  ≔ match m [
| zero. ↦ k ↦ k (distinct_zero A w)
| suc. m ↦ k ↦
    distinct_nn A dec w aper n r m (le_trans m (suc. m) n (le_suc m) h)
      (D ↦
       special_nn A dec w aper n r m (le_trans m (suc. m) n (le_suc m) h)
         (s ↦ k (extend A dec w m D s)))]

{` The theorem. `}
def morse_hedlund (A : Type) (dec : DecEq A) (w : Nat → A)
  (aper : (p N : Nat) → Periodic A w (suc. p) N → Empty) (n : Nat)
  (L : List (List A))
  (cover : (i : Nat) → Elem (List A) (window A w i n) L)
  : Le (suc. n) (length (List A) L)
  ≔ match le_dec (suc. n) (length (List A) L) [
| inl. h ↦ h
| inr. nh ↦
    let short : Le (length (List A) L) n
      ≔ lt_from_not_le (suc. n) (length (List A) L) nh in
    absurd (Le (suc. n) (length (List A) L))
      (repeat_nn A dec w n L cover short
         (r ↦
          distinct_nn A dec w aper n r n (le_refl n)
            (D ↦
             too_many A dec w n L cover short (D .pos) (D .len) (D .nodup))))]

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

{` Two-sided words: maps from the integers. A two-sided word is periodic
when shifting it by some p ≥ 1 changes no letter. Read from position −K
it becomes a one-sided word, its view from −K, whose windows are windows
of the two-sided word. `}
def window2 (A : Type) (w : Int → A) (t : Int) (m : Nat) : List A
  ≔ match m [
| zero. ↦ nil.
| suc. m ↦ cons. (w t) (window2 A w (int_add t (pos. 1)) m)]

def Periodic2 (A : Type) (w : Int → A) (p : Nat) : Type
  ≔ (t : Int) → Id A (w (int_add t (pos. p))) (w t)

def view (A : Type) (w : Int → A) (K : Nat) : Nat → A ≔ i ↦ w (sub_nat i K)

def window_view (A : Type) (w : Int → A) (K i m : Nat)
  : Id (List A) (window A (view A w K) i m) (window2 A w (sub_nat i K) m)
  ≔ match m [
| zero. ↦ nil.
| suc. m ↦
    cons. (refl (w (sub_nat i K)))
      (cat (List A) (window A (view A w K) (suc. i) m)
         (window2 A w (sub_nat (suc. i) K) m)
         (window2 A w (int_add (sub_nat i K) (pos. 1)) m)
         (window_view A w K (suc. i) m)
         (ap (t ↦ window2 A w t m)
            (inv Int (int_add (sub_nat i K) (pos. 1)) (sub_nat (suc. i) K)
               (add_sub_nat i K 1 zero.))))]

def cover_view (A : Type) (w : Int → A) (n : Nat) (L : List (List A))
  (cover : (t : Int) → Elem (List A) (window2 A w t n) L) (K i : Nat)
  : Elem (List A) (window A (view A w K) i n) L
  ≔ tr (List A) (y ↦ Elem (List A) y L) (window2 A w (sub_nat i K) n)
      (window A (view A w K) i n)
      (inv (List A) (window A (view A w K) i n)
         (window2 A w (sub_nat i K) n) (window_view A w K i n))
      (cover (sub_nat i K))

{` Moving the view further left. `}
def view_shift (A : Type) (w : Int → A) (K d i : Nat)
  : Id A (view A w (nat_add K d) (nat_add i d)) (view A w K i)
  ≔ ap w (sub_nat_cancel i K d)

def window_shift (A : Type) (w : Int → A) (K d i m : Nat)
  : Id (List A) (window A (view A w (nat_add K d)) (nat_add i d) m)
      (window A (view A w K) i m)
  ≔ match m [
| zero. ↦ nil.
| suc. m ↦
    cons. (view_shift A w K d i)
      (cat (List A)
         (window A (view A w (nat_add K d)) (suc. (nat_add i d)) m)
         (window A (view A w (nat_add K d)) (nat_add (suc. i) d) m)
         (window A (view A w K) (suc. i) m)
         (ap (j ↦ window A (view A w (nat_add K d)) j m)
            (inv Nat (nat_add (suc. i) d) (suc. (nat_add i d))
               (nat_add_suc_left i d))) (window_shift A w K d (suc. i) m))]

def letter_shift (A : Type) (w : Int → A) (K d i m : Nat)
  : Id A (view A w (nat_add K d) (nat_add (nat_add i d) m))
      (view A w K (nat_add i m))
  ≔ cat A (view A w (nat_add K d) (nat_add (nat_add i d) m))
      (view A w (nat_add K d) (nat_add (nat_add i m) d))
      (view A w K (nat_add i m))
      (ap (view A w (nat_add K d)) (nat_add_right_comm i d m))
      (view_shift A w K d (nat_add i m))

def special_shift (A : Type) (w : Int → A) (K d m : Nat)
  (s : Special A (view A w K) m)
  : Special A (view A w (nat_add K d)) m
  ≔
  let u ≔ view A w (nat_add K d) in
  let v ≔ view A w K in
  (i ≔ nat_add (s .i) d,
   j ≔ nat_add (s .j) d,
   same ≔
     cat (List A) (window A u (nat_add (s .i) d) m) (window A v (s .i) m)
       (window A u (nat_add (s .j) d) m) (window_shift A w K d (s .i) m)
       (cat (List A) (window A v (s .i) m) (window A v (s .j) m)
          (window A u (nat_add (s .j) d) m) (s .same)
          (inv (List A) (window A u (nat_add (s .j) d) m)
             (window A v (s .j) m) (window_shift A w K d (s .j) m))),
   apart ≔ q ↦
     s .apart
       (cat A (v (nat_add (s .i) m)) (u (nat_add (nat_add (s .i) d) m))
          (v (nat_add (s .j) m))
          (inv A (u (nat_add (nat_add (s .i) d) m)) (v (nat_add (s .i) m))
             (letter_shift A w K d (s .i) m))
          (cat A (u (nat_add (nat_add (s .i) d) m))
             (u (nat_add (nat_add (s .j) d) m)) (v (nat_add (s .j) m)) q
             (letter_shift A w K d (s .j) m))))

{` Right special factors of each length below j, all in one view. `}
def Specials (A : Type) (w : Int → A) (j : Nat) : Type
  ≔ Pair Nat (K ↦ (m : Nat) → Le (suc. m) j → Special A (view A w K) m)

def specials_add (A : Type) (w : Int → A) (j : Nat) (S : Specials A w j)
  (K : Nat) (s : Special A (view A w K) j)
  : Specials A w (suc. j)
  ≔ (
  nat_add (S .fst) K,
  m lt ↦ match le_dec (suc. m) j [
  | inl. below ↦ special_shift A w (S .fst) K m (S .snd m below)
  | inr. notbelow ↦
      tr Nat (x ↦ Special A (view A w (nat_add (S .fst) K)) x) j m
        (le_antisym j m (lt_from_not_le (suc. m) j notbelow) lt)
        (tr Nat (k ↦ Special A (view A w k) j) (nat_add K (S .fst))
           (nat_add (S .fst) K) (nat_add_comm K (S .fst))
           (special_shift A w K (S .fst) j s))])

{` A repetition found by search rather than under double negation, with
its positions at most n. `}
def Rep (A : Type) (u : Nat → A) (n : Nat) : Type ≔ sig (
  start : Nat,
  gap : Nat,
  start_le : Le start n,
  gap_lt : Le (suc. gap) n,
  same : Id (List A) (window A u (nat_add (suc. gap) start) n)
           (window A u start n) )

def rep_of (A : Type) (u : Nat → A) (n a b : Nat) (lt : Le (suc. b) a)
  (le : Le a n) (e : Id (List A) (window A u a n) (window A u b n))
  : Rep A u n
  ≔
  let d ≔ le_split (suc. b) a lt in
  let ea : Id Nat (nat_add (suc. (d .fst)) b) a
    ≔ cat Nat (nat_add (suc. (d .fst)) b) (suc. (nat_add (d .fst) b)) a
        (nat_add_suc_left (d .fst) b) (d .snd) in
  (start ≔ b,
   gap ≔ d .fst,
   start_le ≔ le_trans b a n (le_trans b (suc. b) a (le_suc b) lt) le,
   gap_lt ≔
     le_trans (suc. (d .fst)) a n
       (le_from_id_upper (suc. (d .fst)) (nat_add (suc. (d .fst)) b) a ea
          (le_add_right (suc. (d .fst)) (suc. (d .fst)) b
             (le_refl (suc. (d .fst))))) le,
   same ≔
     tr Nat (x ↦ Id (List A) (window A u x n) (window A u b n)) a
       (nat_add (suc. (d .fst)) b)
       (inv Nat (nat_add (suc. (d .fst)) b) a ea) e)

def find_in (A : Type) (dec : DecEq A) (u : Nat → A) (n : Nat) (x : List A)
  (K : Nat)
  : Sum (Pair Nat (b ↦ Prod (Le b K) (Id (List A) x (window A u b n))))
      (Not (Elem (List A) x (windows A u n (upto K))))
  ≔ match K [
| zero. ↦ match list_dec A dec x (window A u zero. n) [
  | inl. e ↦ inl. (zero., ((), e))
  | inr. ne ↦ inr. (el ↦ match el [ inl. e ↦ ne e | inr. el ↦ el ])]
| suc. K ↦ match list_dec A dec x (window A u (suc. K) n) [
  | inl. e ↦ inl. (suc. K, (le_refl K, e))
  | inr. ne ↦ match find_in A dec u n x K [
    | inl. r ↦
        inl.
          (r .fst,
           (le_trans (r .fst) K (suc. K) (r .snd .fst) (le_suc K),
            r .snd .snd))
    | inr. nel ↦ inr. (el ↦ match el [ inl. e ↦ ne e | inr. el ↦ nel el ])]]]

def find_rep (A : Type) (dec : DecEq A) (u : Nat → A) (n K : Nat)
  (le : Le K n)
  : Sum (Rep A u n) (NoDup (List A) (windows A u n (upto K)))
  ≔ match K [
| zero. ↦ inr. (el ↦ el, ())
| suc. K ↦
  match find_rep A dec u n K (le_trans K (suc. K) n (le_suc K) le) [
  | inl. r ↦ inl. r
  | inr. nd ↦ match find_in A dec u n (window A u (suc. K) n) K [
    | inl. r ↦
        inl.
          (rep_of A u n (suc. K) (r .fst) (r .snd .fst) le (r .snd .snd))
    | inr. nel ↦ inr. (nel, nd)]]]

def get_rep (A : Type) (dec : DecEq A) (u : Nat → A) (n : Nat)
  (L : List (List A))
  (cover : (i : Nat) → Elem (List A) (window A u i n) L)
  (short : Le (length (List A) L) n)
  : Rep A u n
  ≔ match find_rep A dec u n n (le_refl n) [
| inl. r ↦ r
| inr. nd ↦
    absurd (Rep A u n)
      (too_many A dec u n L cover short (upto n) (length_upto n) nd)]

{` Every period p ≤ n divides n!. `}
def fact (n : Nat) : Nat ≔ match n [
| zero. ↦ 1
| suc. n ↦ nat_mul (fact n) (suc. n)]

def fact_pos (n : Nat) : Pair Nat (p ↦ Id Nat (fact n) (suc. p))
  ≔ match n [
| zero. ↦ (zero., refl (fact zero.))
| suc. n ↦
    let r ≔ fact_pos n in
    (nat_add (nat_mul (suc. (r .fst)) n) (r .fst),
     ap (x ↦ nat_add (nat_mul x n) x) (r .snd))]

def fact_div (P n : Nat) (one_le : Le 1 P) (le : Le P n)
  : Pair Nat (c ↦ Id Nat (nat_mul P c) (fact n))
  ≔ match n [
| zero. ↦ match P [ zero. ↦ match one_le [ ] | suc. _ ↦ match le [ ] ]
| suc. n ↦ match le_dec P n [
  | inl. below ↦
      let r ≔ fact_div P n one_le below in
      (nat_mul (r .fst) (suc. n),
       calc
         nat_mul P (nat_mul (r .fst) (suc. n))
         = nat_mul (nat_mul P (r .fst)) (suc. n)
             by ← nat_mul_assoc P (r .fst) (suc. n)
         = nat_mul (fact n) (suc. n)
             by ap (x ↦ nat_mul x (suc. n)) (r .snd) ∎)
  | inr. notbelow ↦ (
      fact n,
      calc
        nat_mul P (fact n)
        = nat_mul (suc. n) (fact n)
            by ap (x ↦ nat_mul x (fact n))
                 (le_antisym P (suc. n) le (lt_from_not_le P n notbelow))
        = nat_mul (fact n) (suc. n)
            by nat_mul_comm (suc. n) (fact n) ∎)]]

def periodic_from (A : Type) (u : Nat → A) (P N N' : Nat)
  (per : Periodic A u P N) (le : Le N N')
  : Periodic A u P N'
  ≔ i h ↦ per i (le_trans N N' i le h)

def periodic_mul (A : Type) (u : Nat → A) (P N : Nat)
  (per : Periodic A u P N) (c : Nat)
  : Periodic A u (nat_mul P c) N
  ≔ match c [
| zero. ↦ i _ ↦ ap u (nat_add_zero_left i)
| suc. c ↦ i h ↦ calc
    u (nat_add (nat_add (nat_mul P c) P) i)
    = u (nat_add (nat_mul P c) (nat_add P i))
        by ap u (nat_add_assoc (nat_mul P c) P i)
    = u (nat_add P i)
        by periodic_mul A u P N per c (nat_add P i)
             (le_trans N i (nat_add P i) h (le_add_left P i))
    = u i
        by per i h ∎]

{` If no window of length m ≤ n is right special, and a list of at most n
entries contains every window of length n, then every view repeats a
window by position n, so it is periodic from n with a period p ≤ n,
hence with period n!; and then so is the two-sided word. `}
def views_periodic (A : Type) (dec : DecEq A) (w : Int → A) (n : Nat)
  (L : List (List A))
  (cover : (t : Int) → Elem (List A) (window2 A w t n) L)
  (short : Le (length (List A) L) n) (m : Nat) (h : Le m n)
  (det : (K : Nat) → Determined A (view A w K) m) (K : Nat)
  : Periodic A (view A w K) (fact n) n
  ≔
  let u ≔ view A w K in
  let r ≔ get_rep A dec u n L (cover_view A w n L cover K) short in
  let base : Periodic A u (suc. (r .gap)) (r .start)
    ≔ det_periodic A u m (det K) (suc. (r .gap)) (r .start)
        (shorten A u (nat_add (suc. (r .gap)) (r .start)) (r .start) n m h
           (r .same)) in
  let c ≔ fact_div (suc. (r .gap)) n () (r .gap_lt) in
  periodic_from A u (fact n) (r .start) n
    (tr Nat (x ↦ Periodic A u x (r .start))
       (nat_mul (suc. (r .gap)) (c .fst)) (fact n) (c .snd)
       (periodic_mul A u (suc. (r .gap)) (r .start) base (c .fst)))
    (r .start_le)

def periodic_of_views (A : Type) (w : Int → A) (n P : Nat)
  (per : (K : Nat) → Periodic A (view A w K) P n)
  : Periodic2 A w P
  ≔ t ↦
  let i ≔ nat_add (plus_part t) n in
  let K ≔ nat_add (minus_part t) n in
  let e : Id Int (sub_nat i K) t
    ≔ cat Int (sub_nat i K) (sub_nat (plus_part t) (minus_part t)) t
        (sub_nat_cancel (plus_part t) (minus_part t) n) (sub_nat_parts t)
    in
  calc
    w (int_add t (pos. P))
    = w (int_add (sub_nat i K) (pos. P))
        by ap (z ↦ w (int_add z (pos. P))) (inv Int (sub_nat i K) t e)
    = w (sub_nat (nat_add i P) K)
        by ap w (add_sub_nat i K P zero.)
    = w (sub_nat (nat_add P i) K)
        by ap (x ↦ w (sub_nat x K)) (nat_add_comm i P)
    = w (sub_nat i K)
        by per K i (le_add_left (plus_part t) n)
    = w t
        by ap w e ∎

def det_periodic2 (A : Type) (dec : DecEq A) (w : Int → A) (n : Nat)
  (L : List (List A))
  (cover : (t : Int) → Elem (List A) (window2 A w t n) L)
  (short : Le (length (List A) L) n) (m : Nat) (h : Le m n)
  (det : (K : Nat) → Determined A (view A w K) m)
  : Pair Nat (p ↦ Periodic2 A w (suc. p))
  ≔
  let fp ≔ fact_pos n in
  (fp .fst,
   tr Nat (x ↦ Periodic2 A w x) (fact n) (suc. (fp .fst)) (fp .snd)
     (periodic_of_views A w n (fact n)
        (views_periodic A dec w n L cover short m h det)))

{` Without a period, right special factors of each length below n, in a
common view. `}
def special2_nn (A : Type) (dec : DecEq A) (w : Int → A)
  (aper : (p : Nat) → Periodic2 A w (suc. p) → Empty) (n : Nat)
  (L : List (List A))
  (cover : (t : Int) → Elem (List A) (window2 A w t n) L)
  (short : Le (length (List A) L) n) (m : Nat) (h : Le m n)
  : NN (Pair Nat (K ↦ Special A (view A w K) m))
  ≔ no ↦
  let per
    ≔ det_periodic2 A dec w n L cover short m h
        (K ↦ det_of_no_special A dec (view A w K) m (s ↦ no (K, s))) in
  aper (per .fst) (per .snd)

def specials_nn (A : Type) (dec : DecEq A) (w : Int → A)
  (aper : (p : Nat) → Periodic2 A w (suc. p) → Empty) (n : Nat)
  (L : List (List A))
  (cover : (t : Int) → Elem (List A) (window2 A w t n) L)
  (short : Le (length (List A) L) n) (j : Nat) (h : Le j n)
  : NN (Specials A w j)
  ≔ match j [
| zero. ↦ k ↦ k (zero., (m lt ↦ match lt [ ]))
| suc. j ↦ k ↦
    let h1 ≔ le_trans j (suc. j) n (le_suc j) h in
    specials_nn A dec w aper n L cover short j h1
      (S ↦
       special2_nn A dec w aper n L cover short j h1
         (s ↦ k (specials_add A w j S (s .fst) (s .snd))))]

def distinct_of (A : Type) (dec : DecEq A) (u : Nat → A) (j : Nat)
  (sp : (m : Nat) → Le (suc. m) j → Special A u m) (m : Nat) (h : Le m j)
  : Distinct A u m
  ≔ match m [
| zero. ↦ distinct_zero A u
| suc. m ↦
    extend A dec u m
      (distinct_of A dec u j sp m (le_trans m (suc. m) j (le_suc m) h))
      (sp m h)]

{` The theorem for two-sided words. `}
def morse_hedlund_two_sided (A : Type) (dec : DecEq A) (w : Int → A)
  (aper : (p : Nat) → Periodic2 A w (suc. p) → Empty) (n : Nat)
  (L : List (List A))
  (cover : (t : Int) → Elem (List A) (window2 A w t n) L)
  : Le (suc. n) (length (List A) L)
  ≔ match le_dec (suc. n) (length (List A) L) [
| inl. h ↦ h
| inr. nh ↦
    let short : Le (length (List A) L) n
      ≔ lt_from_not_le (suc. n) (length (List A) L) nh in
    absurd (Le (suc. n) (length (List A) L))
      (specials_nn A dec w aper n L cover short n (le_refl n)
         (S ↦
          let u ≔ view A w (S .fst) in
          let D ≔ distinct_of A dec u n (S .snd) n (le_refl n) in
          too_many A dec u n L (cover_view A w n L cover (S .fst)) short
            (D .pos) (D .len) (D .nodup)))]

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
