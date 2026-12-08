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
has at least n + 1 factors of each length n (two_sided_fib_bound). That
it has exactly n + 1, those of the one-sided word, is not formalised. `}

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
