{` The Morse–Hedlund theorem: an infinite word that is not eventually
periodic has at least n + 1 factors of each length n. With complexity.ny
this shows that the Fibonacci word, which has exactly n + 1, is as simple
as a word without an eventual period can be.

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

This is the theorem for one-sided words and eventual periods. The
exploration cites it for two-sided words and periods; that version is
not formalised. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"
import "complexity"
import "aperiodicity"
import "recurrence"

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
