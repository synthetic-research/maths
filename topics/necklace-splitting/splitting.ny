{` Necklace splitting: the theorem, for two recipients.

Pálvölgyi's Theorem 2.2. Prescribe, for each colour j, the recipient
big j that gets ⌈a_j/2⌉ beads of colour j, the other getting ⌊a_j/2⌋.
Then some allocation gives exactly these shares (Prescribed), with at
most k cuts (prescribed_split). In particular every string in k colours
has a fair split with at most k cuts (fair_split).

The allocation is found by search. The allocations of N beads are tried
in turn, each tested for the prescribed shares and the bound
(alloc_search, good_dec), and the first that passes is returned. The
octahedral Tucker lemma of lib/tucker.ny is used only to show that the
search does not fail (search_never_fails), so computing a split does not
evaluate it.

Why the search does not fail. When k ≥ N − 1, giving the beads of each
colour alternately, starting from the recipient prescribed the larger
share, passes the test (alternate_good). Otherwise suppose that no
allocation passes. The partial allocations x : Fin N → Option Bool are
the sign vectors of lib/tucker.ny; label them with Pálvölgyi's labelling
from labels.ny, its values 1 to N − 1 read as Fin (N − 1)
(split_label).

- A partial allocation that assigns a bead and gets no label would
complete to an allocation that passes. No recipient holds more than half
of a colour in it (no_majority), so the unassigned beads can be given out to
meet the prescribed shares (fill, fill_share), and every completion has
at most M(x) ≤ k cuts (completion_good). So every nonzero sign vector is
labelled (labelled_from_no).
- The labelling is then antipodal, by its equivariance in
equivariance.ny (split_label_anti), so tucker_octahedral gives a nonzero
x and a y extending x with opposite labels.
- No such pair exists (edge_with_labels). Colours give values at most
k, and cuts at least k + 1. Opposite labels from the same colour would
give both recipients more than half of it in y (majority_clash).
Opposite labels from cuts have M(y) = M(x), and then sign stability
gives σ(y) = σ(x), not its swap (cut_clash).

Examples. Splits computed by the search (split_examples), on strings
with colours of an odd number of beads and k < N − 1, and on the block
string of optimality.ny, and their numbers of cuts: the block string
gets all k (split_cuts). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/tucker"
import "allocations"
import "max_cuts"
import "labels"
import "equivariance"

{` Counting and arithmetic. `}
def tally_add (b : Bool) (p r : Nat)
  : Id Nat (tally b (nat_add p r)) (nat_add (tally b p) r)
  ≔ match b [
| true. ↦
    inv Nat (nat_add (suc. p) r) (suc. (nat_add p r))
      (nat_add_suc_left p r)
| false. ↦ refl (nat_add p r)]

def tally_mono (b : Bool) (p r : Nat) (h : Le p r)
  : Le (tally b p) (tally b r)
  ≔ match b [ true. ↦ h | false. ↦ h ]

def le_tally_self (b : Bool) (r : Nat) : Le r (tally b r) ≔ match b [
| true. ↦ le_suc r
| false. ↦ le_refl r]

def tally_pos (b : Bool) (r : Nat) (h : Le 1 (tally b r))
  : Sum (IsTrue b) (Le 1 r)
  ≔ match b [ true. ↦ inl. () | false. ↦ inr. h ]

def le_tally_false (e : Bool) (a u : Nat)
  (h : Le a (tally (band e false.) u))
  : Le a u
  ≔ match e [ true. ↦ h | false. ↦ h ]

def band_true (a b : Bool) (h : IsTrue (band a b))
  : Prod (IsTrue a) (IsTrue b)
  ≔ match a [ true. ↦ ((), h) | false. ↦ match h [ ] ]

def beq_self (b : Bool) : Id Bool (beq b b) true. ≔ match b [
| true. ↦ refl true.
| false. ↦ refl true.]

def beq_bnot_self (b : Bool) : Id Bool (beq (bnot b) b) false. ≔ match b [
| true. ↦ refl false.
| false. ↦ refl false.]

def nat_sub_le (a b : Nat) : Le (nat_sub a b) a ≔ match b [
| zero. ↦ le_refl a
| suc. b ↦ match a [
  | zero. ↦ ()
  | suc. a ↦ le_trans (nat_sub a b) a (suc. a) (nat_sub_le a b) (le_suc a)]]

def pred_le (a m : Nat) (h : Le a (suc. m)) : Le (nat_pred a) m ≔ match a [
| zero. ↦ ()
| suc. _ ↦ h]

def pred_injective (a b : Nat) (ha : Le 1 a) (hb : Le 1 b)
  (e : Id Nat (nat_pred a) (nat_pred b))
  : Id Nat a b
  ≔ match a [
| zero. ↦ match ha [ ]
| suc. a ↦ match b [ zero. ↦ match hb [ ] | suc. b ↦ suc. e ]]

def le_zero_add (n : Nat) (h : Le n zero.) : Id Nat zero. (nat_add zero. n)
  ≔ match n [ zero. ↦ refl zero. | suc. _ ↦ match h [ ] ]

def pos_from_double (s : Nat) (h : Le 1 (nat_add s s)) : Le 1 s ≔ match s [
| zero. ↦ h
| suc. _ ↦ ()]

{` Halves. `}
def half_pair (a : Nat)
  : Prod (Le (half a) (half_up a)) (Le (half_up a) (suc. (half a)))
  ≔ match a [
| zero. ↦ ((), ())
| suc. a ↦
    let ih ≔ half_pair a in
    (ih .snd, ih .fst)]

def half_add (a : Nat) : Id Nat (nat_add (half a) (half_up a)) a
  ≔ match a [
| zero. ↦ refl zero.
| suc. a ↦
    suc.
      (cat Nat (nat_add (half_up a) (half a))
         (nat_add (half a) (half_up a)) a
         (nat_add_comm (half_up a) (half a)) (half_add a))]

def half_le (s a : Nat) (h : Le (nat_add s s) a) : Le s (half a)
  ≔ match s [
| zero. ↦ ()
| suc. s ↦ match a [
  | zero. ↦ match h [ ]
  | suc. a ↦ match a [
    | zero. ↦
      match
        tr Nat (y ↦ Le y zero.) (nat_add (suc. s) s) (suc. (nat_add s s))
          (nat_add_suc_left s s) h [ ]
    | suc. a ↦
        half_le s a
          (tr Nat (y ↦ Le y (suc. a)) (nat_add (suc. s) s)
             (suc. (nat_add s s)) (nat_add_suc_left s s) h)]]]

def half_double (q : Nat) : Id Nat (half (nat_add q q)) q ≔ match q [
| zero. ↦ refl zero.
| suc. q ↦
    cat Nat (half_up (nat_add (suc. q) q)) (half_up (suc. (nat_add q q)))
      (suc. q) (ap half_up (nat_add_suc_left q q)) (suc. (half_double q))]

def half_up_double (q : Nat) : Id Nat (half_up (nat_add q q)) q ≔ match q [
| zero. ↦ refl zero.
| suc. q ↦
    suc.
      (cat Nat (half (nat_add (suc. q) q)) (half (suc. (nat_add q q))) q
         (ap half (nat_add_suc_left q q)) (half_up_double q))]

def level_halves_sum (p q : Nat) (l : Level p q)
  : Prod (Id Nat p (half_up (nat_add p q))) (Id Nat q (half (nat_add p q)))
  ≔ match l [
| inl. e ↦
    tr Nat
      (r ↦
       Prod (Id Nat r (half_up (nat_add r q)))
         (Id Nat q (half (nat_add r q)))) q p (inv Nat p q e)
      (inv Nat (half_up (nat_add q q)) q (half_up_double q),
       inv Nat (half (nat_add q q)) q (half_double q))
| inr. e ↦
    tr Nat
      (r ↦
       Prod (Id Nat r (half_up (nat_add r q)))
         (Id Nat q (half (nat_add r q)))) (suc. q) p (inv Nat p (suc. q) e)
      (tr Nat (b ↦ Prod (Id Nat (suc. q) (half_up b)) (Id Nat q (half b)))
         (suc. (nat_add q q)) (nat_add (suc. q) q)
         (inv Nat (nat_add (suc. q) q) (suc. (nat_add q q))
            (nat_add_suc_left q q))
         (suc. (inv Nat (half (nat_add q q)) q (half_double q)),
          inv Nat (half_up (nat_add q q)) q (half_up_double q)))]

def level_halves (p q a : Nat) (e : Id Nat a (nat_add p q)) (l : Level p q)
  : Prod (Id Nat p (half_up a)) (Id Nat q (half a))
  ≔ tr Nat (b ↦ Prod (Id Nat p (half_up b)) (Id Nat q (half b)))
      (nat_add p q) a (inv Nat a (nat_add p q) e) (level_halves_sum p q l)

{` How many beads the completion gives to the recipient prescribed the
larger share: the difference d = ⌈a/2⌉ − p. If neither recipient holds
more than half, it fits into the unassigned beads (need_bound), and
p + d = ⌈a/2⌉ (need_sum). The other recipient then gets ⌊a/2⌋
(other_share). `}
def need_sum (a p : Nat) (h : Le (nat_add p p) a)
  : Id Nat (nat_add p (nat_sub (half_up a) p)) (half_up a)
  ≔ cat Nat (nat_add p (nat_sub (half_up a) p))
      (nat_add (nat_sub (half_up a) p) p) (half_up a)
      (nat_add_comm p (nat_sub (half_up a) p))
      (sub_add_from_le (half_up a) p
         (le_trans p (half a) (half_up a) (half_le p a h)
            (half_pair a .fst)))

def need_bound (a p q u : Nat) (ea : Id Nat a (nat_add (nat_add p q) u))
  (hp : Le (nat_add p p) a) (hq : Le (nat_add q q) a)
  : Le (nat_sub (half_up a) p) u
  ≔
  let d ≔ nat_sub (half_up a) p in
  let s1 : Id Nat (nat_add d (nat_add p q)) (nat_add (half_up a) q)
    ≔ cat Nat (nat_add d (nat_add p q)) (nat_add (nat_add d p) q)
        (nat_add (half_up a) q)
        (inv Nat (nat_add (nat_add d p) q) (nat_add d (nat_add p q))
           (nat_add_assoc d p q))
        (ap (r ↦ nat_add r q)
           (sub_add_from_le (half_up a) p
              (le_trans p (half a) (half_up a) (half_le p a hp)
                 (half_pair a .fst)))) in
  let s2 : Le (nat_add (half_up a) q) (nat_add (half_up a) (half a))
    ≔ add_le_add_left q (half a) (half_up a) (half_le q a hq) in
  let s3 : Id Nat (nat_add (half_up a) (half a)) (nat_add u (nat_add p q))
    ≔ cat Nat (nat_add (half_up a) (half a)) a (nat_add u (nat_add p q))
        (cat Nat (nat_add (half_up a) (half a))
           (nat_add (half a) (half_up a)) a
           (nat_add_comm (half_up a) (half a)) (half_add a))
        (cat Nat a (nat_add (nat_add p q) u) (nat_add u (nat_add p q)) ea
           (nat_add_comm (nat_add p q) u)) in
  le_from_add_le_add_right (nat_add p q) d u
    (tr Nat (y ↦ Le (nat_add d (nat_add p q)) y)
       (nat_add (half_up a) (half a)) (nat_add u (nat_add p q)) s3
       (tr Nat (y ↦ Le y (nat_add (half_up a) (half a)))
          (nat_add (half_up a) q) (nat_add d (nat_add p q))
          (inv Nat (nat_add d (nat_add p q)) (nat_add (half_up a) q) s1) s2))

def other_share (s s' a : Nat) (hb : Id Nat s (half_up a))
  (e : Id Nat a (nat_add s s'))
  : Id Nat s' (half a)
  ≔ nat_add_cancel_left (half_up a) s' (half a)
      (cat Nat (nat_add (half_up a) s') a (nat_add (half_up a) (half a))
         (cat Nat (nat_add (half_up a) s') (nat_add s s') a
            (ap (r ↦ nat_add r s') (inv Nat s (half_up a) hb))
            (inv Nat a (nat_add s s') e))
         (cat Nat a (nat_add (half a) (half_up a))
            (nat_add (half_up a) (half a))
            (inv Nat (nat_add (half a) (half_up a)) a (half_add a))
            (nat_add_comm (half a) (half_up a))))

{` Two recipients each holding more than half of a colour: impossible
when one share can only grow (double_clash). `}
def double_clash (a p p' q : Nat) (hx : Le (suc. a) (nat_add p p))
  (hy : Le (suc. a) (nat_add q q)) (mono : Le p p')
  (sum : Le (nat_add p' q) a)
  : Empty
  ≔
  let s1
    : Le (nat_add (suc. a) (suc. a)) (nat_add (nat_add p p) (nat_add q q))
    ≔ add_le_add (suc. a) (nat_add p p) (suc. a) (nat_add q q) hx hy in
  let s2
    : Le (nat_add (nat_add p p) (nat_add q q))
        (nat_add (nat_add p' p') (nat_add q q))
    ≔ add_le_add_right (nat_add p p) (nat_add p' p') (nat_add q q)
        (add_le_add p p' p p' mono mono) in
  let s3 : Le (nat_add (nat_add p' q) (nat_add p' q)) (nat_add a a)
    ≔ add_le_add (nat_add p' q) a (nat_add p' q) a sum sum in
  let s4 : Le (nat_add (nat_add p' p') (nat_add q q)) (nat_add a a)
    ≔ tr Nat (y ↦ Le y (nat_add a a))
        (nat_add (nat_add p' q) (nat_add p' q))
        (nat_add (nat_add p' p') (nat_add q q))
        (inv Nat (nat_add (nat_add p' p') (nat_add q q))
           (nat_add (nat_add p' q) (nat_add p' q))
           (nat_add_interchange p' p' q q)) s3 in
  let s5 : Le (nat_add (suc. a) (suc. a)) (nat_add a a)
    ≔ le_trans (nat_add (suc. a) (suc. a))
        (nat_add (nat_add p p) (nat_add q q)) (nat_add a a) s1
        (le_trans (nat_add (nat_add p p) (nat_add q q))
           (nat_add (nat_add p' p') (nat_add q q)) (nat_add a a) s2 s4) in
  let s6 : Le (suc. (suc. (nat_add a a))) (nat_add a a)
    ≔ tr Nat (y ↦ Le (suc. y) (nat_add a a)) (nat_add (suc. a) a)
        (suc. (nat_add a a)) (nat_add_suc_left a a) s5 in
  no_suc_le_self (nat_add a a)
    (le_trans (suc. (nat_add a a)) (suc. (suc. (nat_add a a)))
       (nat_add a a) (le_suc (suc. (nat_add a a))) s6)

{` The labels as elements of Fin (N − 1): the value v goes to v − 1,
clamped (fin_clamp), which is one-to-one below the bound
(index_injective). `}
def fin_clamp (m u : Nat) : Fin (suc. m) ≔ match m [
| zero. ↦ none.
| suc. m ↦ match u [ zero. ↦ none. | suc. u ↦ some. (fin_clamp m u) ]]

def fin_val_clamp (m u : Nat) (h : Le u m)
  : Id Nat (fin_val (suc. m) (fin_clamp m u)) u
  ≔ match m [
| zero. ↦ match u [ zero. ↦ refl zero. | suc. _ ↦ match h [ ] ]
| suc. m ↦ match u [
  | zero. ↦ refl zero.
  | suc. u ↦ suc. (fin_val_clamp m u h)]]

def index_injective (m u v : Nat) (hu : Le u m) (hv : Le v m)
  (e : Id (Fin (suc. m)) (fin_clamp m u) (fin_clamp m v))
  : Id Nat u v
  ≔ cat Nat u (fin_val (suc. m) (fin_clamp m u)) v
      (inv Nat (fin_val (suc. m) (fin_clamp m u)) u (fin_val_clamp m u hu))
      (cat Nat (fin_val (suc. m) (fin_clamp m u))
         (fin_val (suc. m) (fin_clamp m v)) v (ap (fin_val (suc. m)) e)
         (fin_val_clamp m v hv))

def label_of (m : Nat) (o : Option (Prod Nat Bool)) : Label (suc. m)
  ≔ match o [
| none. ↦ (none., true.)
| some. l ↦ (fin_clamp m (nat_pred (l .fst)), l .snd)]

def split_label (m k : Nat) (c : BeadString (suc. (suc. m)) k)
  (x : SignVec (suc. (suc. m)))
  : Label (suc. m)
  ≔ label_of m (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c x)

{` Searching the allocations. Each bead is given true, then false. A
search that fails at every allocation built bead by bead fails at every
allocation, by function extensionality (vcons_eta_at). `}
def AllocSearch (n : Nat) (P : (Fin n → Bool) → Type) : Type
  ≔ Sum (Pair (Fin n → Bool) P) ((z : Fin n → Bool) → Not (P z))

def empty_eta_at (z : Fin zero. → Bool) (i : Fin zero.)
  : Id Bool (z i) (empty_allocation Bool i)
  ≔ match i [ ]

def vcons_eta_at (n : Nat) (z : Fin (suc. n) → Bool) (i : Fin (suc. n))
  : Id Bool (z i) (vcons Bool n (z none.) (j ↦ z (some. j)) i)
  ≔ match i [ none. ↦ refl (z none.) | some. j ↦ refl (z (some. j)) ]

def no_cons (n : Nat) (P : (Fin (suc. n) → Bool) → Type)
  (nt : (zs : Fin n → Bool) → Not (P (vcons Bool n true. zs)))
  (nf : (zs : Fin n → Bool) → Not (P (vcons Bool n false. zs))) (b : Bool)
  (zs : Fin n → Bool)
  : Not (P (vcons Bool n b zs))
  ≔ match b [ true. ↦ nt zs | false. ↦ nf zs ]

def alloc_search_zero (P : (Fin zero. → Bool) → Type)
  (d : Dec (P (empty_allocation Bool)))
  : AllocSearch zero. P
  ≔ match d [
| inl. p ↦ inl. (empty_allocation Bool, p)
| inr. q ↦
    inr.
      (z p ↦
       q
         (tr (Fin zero. → Bool) P z (empty_allocation Bool)
            (funext (Fin zero.) Bool z (empty_allocation Bool)
               (empty_eta_at z)) p))]

def alloc_search_false (n : Nat) (P : (Fin (suc. n) → Bool) → Type)
  (nt : (zs : Fin n → Bool) → Not (P (vcons Bool n true. zs)))
  (s : AllocSearch n (zs ↦ P (vcons Bool n false. zs)))
  : AllocSearch (suc. n) P
  ≔ match s [
| inl. w ↦ inl. (vcons Bool n false. (w .fst), w .snd)
| inr. nf ↦
    inr.
      (z p ↦
       no_cons n P nt nf (z none.) (j ↦ z (some. j))
         (tr (Fin (suc. n) → Bool) P z
            (vcons Bool n (z none.) (j ↦ z (some. j)))
            (funext (Fin (suc. n)) Bool z
               (vcons Bool n (z none.) (j ↦ z (some. j)))
               (vcons_eta_at n z)) p))]

def alloc_search (n : Nat) (P : (Fin n → Bool) → Type)
  (d : (z : Fin n → Bool) → Dec (P z))
  : AllocSearch n P
  ≔ match n [
| zero. ↦ alloc_search_zero P (d (empty_allocation Bool))
| suc. n ↦
    alloc_search_step n P d
      (alloc_search n (zs ↦ P (vcons Bool n true. zs))
         (zs ↦ d (vcons Bool n true. zs)))]

and alloc_search_step (n : Nat) (P : (Fin (suc. n) → Bool) → Type)
  (d : (z : Fin (suc. n) → Bool) → Dec (P z))
  (s : AllocSearch n (zs ↦ P (vcons Bool n true. zs)))
  : AllocSearch (suc. n) P
  ≔ match s [
| inl. w ↦ inl. (vcons Bool n true. (w .fst), w .snd)
| inr. nt ↦
    alloc_search_false n P nt
      (alloc_search n (zs ↦ P (vcons Bool n false. zs))
         (zs ↦ d (vcons Bool n false. zs)))]

{` The test: the prescribed shares and at most k cuts. `}
def Prescribed (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (z : Allocation N Bool)
  : Type
  ≔ (j : Fin k)
    → Prod
        (Id Nat (share Bool bool_recipients N k c z j (big j))
           (half_up (colour_count N k c j)))
        (Id Nat (share Bool bool_recipients N k c z j (bnot (big j)))
           (half (colour_count N k c j)))

def Good (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (z : Allocation N Bool)
  : Type
  ≔ Prod (Prescribed N k c big z) (Le (cuts Bool bool_recipients N z) k)

def PrescribedSplit (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  : Type
  ≔ sig (
  alloc : Allocation N Bool,
  shares : Prescribed N k c big alloc,
  few_cuts : Le (cuts Bool bool_recipients N alloc) k )

def dec_forall_fin (n : Nat) (Q : Fin n → Type)
  (d : (j : Fin n) → Dec (Q j))
  : Dec ((j : Fin n) → Q j)
  ≔ match fin_search n (j ↦ Not (Q j)) (j ↦ dec_not (Q j) (d j)) [
| inl. w ↦ inr. (f ↦ w .snd (f (w .fst)))
| inr. g ↦ inl. (j ↦ dec_not_not_elim (Q j) (d j) (g j))]

def good_dec (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (z : Allocation N Bool)
  : Dec (Good N k c big z)
  ≔ dec_prod (Prescribed N k c big z)
      (Le (cuts Bool bool_recipients N z) k)
      (dec_forall_fin k
         (j ↦
          Prod
            (Id Nat (share Bool bool_recipients N k c z j (big j))
               (half_up (colour_count N k c j)))
            (Id Nat (share Bool bool_recipients N k c z j (bnot (big j)))
               (half (colour_count N k c j))))
         (j ↦
          dec_prod
            (Id Nat (share Bool bool_recipients N k c z j (big j))
               (half_up (colour_count N k c j)))
            (Id Nat (share Bool bool_recipients N k c z j (bnot (big j)))
               (half (colour_count N k c j)))
            (nat_dec (share Bool bool_recipients N k c z j (big j))
               (half_up (colour_count N k c j)))
            (nat_dec (share Bool bool_recipients N k c z j (bnot (big j)))
               (half (colour_count N k c j)))))
      (le_dec (cuts Bool bool_recipients N z) k)

{` Many cuts: the alternating allocation, started at big, passes. `}
def alternate_good (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (h : Le (nat_pred N) k)
  : Good N k c big (alternate Bool bool_recipients N k big c)
  ≔ (
  j ↦
    level_halves
      (share Bool bool_recipients N k c
         (alternate Bool bool_recipients N k big c) j (big j))
      (share Bool bool_recipients N k c
         (alternate Bool bool_recipients N k big c) j (bnot (big j)))
      (colour_count N k c j)
      (colour_count_shares N k c (alternate Bool bool_recipients N k big c)
         j (big j)) (alternate_level N k big c j),
  le_trans
    (cuts Bool bool_recipients N (alternate Bool bool_recipients N k big c))
    (nat_pred N) k
    (cuts_le Bool bool_recipients N
       (alternate Bool bool_recipients N k big c)) h)

{` The first value of a family, and options. `}
def first_some_none_at (A : Type) (n : Nat) (f : Fin n → Option A)
  (e : Id (Option A) (first_some A n f) none.) (i : Fin n)
  : Id (Option A) (f i) none.
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ first_some_none_step A n (f none.) (j ↦ f (some. j)) e .fst
  | some. j ↦ first_some_none_step A n (f none.) (j ↦ f (some. j)) e .snd j]]

and first_some_none_step (A : Type) (n : Nat) (o : Option A)
  (fs : Fin n → Option A)
  (e : Id (Option A) (first_some_step A n o fs) none.)
  : Prod (Id (Option A) o none.) ((j : Fin n) → Id (Option A) (fs j) none.)
  ≔ match o [
| none. ↦ (refl (none. : Option A), j ↦ first_some_none_at A n fs e j)
| some. a ↦ match no_some_eq_none A a e [ ]]

def first_some_some (A : Type) (n : Nat) (f : Fin n → Option A) (a : A)
  (e : Id (Option A) (first_some A n f) (some. a))
  : Pair (Fin n) (i ↦ Id (Option A) (f i) (some. a))
  ≔ match n [
| zero. ↦ match no_none_eq_some A a e [ ]
| suc. n ↦ match first_some_some_step A n (f none.) (j ↦ f (some. j)) a e [
  | inl. h ↦ (none., h)
  | inr. w ↦ (some. (w .fst), w .snd)]]

and first_some_some_step (A : Type) (n : Nat) (o : Option A)
  (fs : Fin n → Option A) (a : A)
  (e : Id (Option A) (first_some_step A n o fs) (some. a))
  : Sum (Id (Option A) o (some. a))
      (Pair (Fin n) (j ↦ Id (Option A) (fs j) (some. a)))
  ≔ match o [
| none. ↦ inr. (first_some_some A n fs a e)
| some. _ ↦ inl. e]

def option_map_none (A B : Type) (f : A → B) (o : Option A)
  (e : Id (Option B) (option_map A B f o) none.)
  : Id (Option A) o none.
  ≔ match o [
| none. ↦ refl (none. : Option A)
| some. a ↦ match no_some_eq_none B (f a) e [ ]]

def option_map_some (A B : Type) (f : A → B) (o : Option A) (b : B)
  (e : Id (Option B) (option_map A B f o) (some. b))
  : Pair A (a ↦ Prod (Id (Option A) o (some. a)) (Id B (f a) b))
  ≔ match o [
| none. ↦ match no_none_eq_some B b e [ ]
| some. a ↦ (a, (refl (some. a : Option A), some_injective B (f a) b e))]

def keep_some (b v u : Bool)
  (e : Id (Option Bool) (keep Bool b v) (some. u))
  : Prod (IsTrue b) (Id Bool v u)
  ≔ match b [
| true. ↦ ((), some_injective Bool v u e)
| false. ↦ match no_none_eq_some Bool u e [ ]]

def keep_true_ne (b v : Bool) (h : IsTrue b)
  (e : Id (Option Bool) (keep Bool b v) none.)
  : Empty
  ≔ match b [ true. ↦ no_some_eq_none Bool v e | false. ↦ h ]

{` The colour label: sound, and given whenever some recipient holds more
than half of a colour. `}
def excess_step_sound (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (j : Fin k) (b : Bool) (o : Option Bool)
  (u : Bool)
  (e : Id (Option Bool) (excess_at_step Bool bool_recipients N k c x j b o)
         (some. u))
  : IsTrue
      (more_than_half (partial_share Bool bool_recipients N k c x j u)
         (colour_count N k c j))
  ≔ match o [
| none. ↦ match no_none_eq_some Bool u e [ ]
| some. v ↦
    let ks
      ≔ keep_some
          (band b
             (more_than_half
                (partial_share Bool bool_recipients N k c x j v)
                (colour_count N k c j))) v u e in
    tr Bool
      (w ↦
       IsTrue
         (more_than_half (partial_share Bool bool_recipients N k c x j w)
            (colour_count N k c j))) v u (ks .snd)
      (band_true b
         (more_than_half (partial_share Bool bool_recipients N k c x j v)
            (colour_count N k c j)) (ks .fst) .snd)]

def excess_holder_sound (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (j : Fin k) (u : Bool)
  (e : Id (Option Bool) (excess_holder Bool bool_recipients N k c x j)
         (some. u))
  : IsTrue
      (more_than_half (partial_share Bool bool_recipients N k c x j u)
         (colour_count N k c j))
  ≔
  let w
    ≔ first_some_some Bool N
        (i ↦
         excess_at_step Bool bool_recipients N k c x j (fin_eqb k (c i) j)
           (x i)) u e in
  excess_step_sound N k c x j (fin_eqb k (c (w .fst)) j) (x (w .fst)) u
    (w .snd)

def colour_label_sound (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (l : Prod (Fin k) Bool)
  (e : Id (Option (Prod (Fin k) Bool))
         (colour_label Bool bool_recipients N k c x) (some. l))
  : IsTrue
      (more_than_half
         (partial_share Bool bool_recipients N k c x (l .fst) (l .snd))
         (colour_count N k c (l .fst)))
  ≔
  let w
    ≔ first_some_some (Prod (Fin k) Bool) k
        (j ↦
         option_map Bool (Prod (Fin k) Bool) (t ↦ (j, t))
           (excess_holder Bool bool_recipients N k c x j)) l e in
  let om
    ≔ option_map_some Bool (Prod (Fin k) Bool) (t ↦ (w .fst, t))
        (excess_holder Bool bool_recipients N k c x (w .fst)) l (w .snd) in
  tr (Prod (Fin k) Bool)
    (l' ↦
     IsTrue
       (more_than_half
          (partial_share Bool bool_recipients N k c x (l' .fst) (l' .snd))
          (colour_count N k c (l' .fst)))) (w .fst, om .fst) l
    (om .snd .snd)
    (excess_holder_sound N k c x (w .fst) (om .fst) (om .snd .fst))

def share_witness (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (j : Fin k) (t : Bool)
  (pos : Le 1 (partial_share Bool bool_recipients N k c x j t))
  : Pair (Fin N)
      (i ↦
       Prod (IsTrue (fin_eqb k (c i) j))
         (IsTrue (holds Bool bool_recipients (x i) t)))
  ≔ match N [
| zero. ↦ match pos [ ]
| suc. N ↦
  match
    tally_pos
      (band (fin_eqb k (c none.) j)
         (holds Bool bool_recipients (x none.) t))
      (partial_share Bool bool_recipients N k (i ↦ c (some. i))
         (i ↦ x (some. i)) j t) pos [
  | inl. h ↦ (
      none.,
      band_true (fin_eqb k (c none.) j)
        (holds Bool bool_recipients (x none.) t) h)
  | inr. h ↦
      let w
        ≔ share_witness N k (i ↦ c (some. i)) (i ↦ x (some. i)) j t h in
      (some. (w .fst), w .snd)]]

def excess_some_absurd (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (j : Fin k) (b : Bool) (o : Option Bool)
  (t : Bool) (hb : IsTrue b) (ho : IsTrue (holds Bool bool_recipients o t))
  (hm : IsTrue
          (more_than_half (partial_share Bool bool_recipients N k c x j t)
             (colour_count N k c j)))
  (e : Id (Option Bool) (excess_at_step Bool bool_recipients N k c x j b o)
         none.)
  : Empty
  ≔ match b [
| false. ↦ hb
| true. ↦ match o [
  | none. ↦ ho
  | some. u ↦
      keep_true_ne
        (more_than_half (partial_share Bool bool_recipients N k c x j u)
           (colour_count N k c j)) u
        (tr Bool
           (w ↦
            IsTrue
              (more_than_half
                 (partial_share Bool bool_recipients N k c x j w)
                 (colour_count N k c j))) t u
           (inv Bool u t (id_from_beq u t ho)) hm) e]]

def majority_absurd (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool)
  (e : Id (Option (Prod (Fin k) Bool))
         (colour_label Bool bool_recipients N k c x) none.) (j : Fin k)
  (t : Bool)
  (m : Le (suc. (colour_count N k c j))
         (nat_add (partial_share Bool bool_recipients N k c x j t)
            (partial_share Bool bool_recipients N k c x j t)))
  : Empty
  ≔
  let s ≔ partial_share Bool bool_recipients N k c x j t in
  let hm : IsTrue (more_than_half s (colour_count N k c j))
    ≔ decide_complete (Le (suc. (colour_count N k c j)) (nat_add s s))
        (Not (Le (suc. (colour_count N k c j)) (nat_add s s)))
        (le_dec (suc. (colour_count N k c j)) (nat_add s s)) m (q r ↦ q r)
    in
  let w
    ≔ share_witness N k c x j t
        (pos_from_double s
           (le_trans 1 (suc. (colour_count N k c j)) (nat_add s s) () m))
    in
  let eh
    : Id (Option Bool) (excess_holder Bool bool_recipients N k c x j) none.
    ≔ option_map_none Bool (Prod (Fin k) Bool) (u ↦ (j, u))
        (excess_holder Bool bool_recipients N k c x j)
        (first_some_none_at (Prod (Fin k) Bool) k
           (j' ↦
            option_map Bool (Prod (Fin k) Bool) (u ↦ (j', u))
              (excess_holder Bool bool_recipients N k c x j')) e j) in
  excess_some_absurd N k c x j (fin_eqb k (c (w .fst)) j) (x (w .fst)) t
    (w .snd .fst) (w .snd .snd) hm
    (first_some_none_at Bool N
       (i ↦
        excess_at_step Bool bool_recipients N k c x j (fin_eqb k (c i) j)
          (x i)) eh (w .fst))

def no_majority (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool)
  (e : Id (Option (Prod (Fin k) Bool))
         (colour_label Bool bool_recipients N k c x) none.) (j : Fin k)
  (t : Bool)
  : Le
      (nat_add (partial_share Bool bool_recipients N k c x j t)
         (partial_share Bool bool_recipients N k c x j t))
      (colour_count N k c j)
  ≔ match
      le_dec (suc. (colour_count N k c j))
        (nat_add (partial_share Bool bool_recipients N k c x j t)
           (partial_share Bool bool_recipients N k c x j t)) [
| inl. m ↦ match majority_absurd N k c x e j t m [ ]
| inr. q ↦
    lt_from_not_le (suc. (colour_count N k c j))
      (nat_add (partial_share Bool bool_recipients N k c x j t)
         (partial_share Bool bool_recipients N k c x j t)) q]

{` Shares in partial allocations: they only grow along extension
(partial_share_mono), and with the unassigned beads they make up the
colour (colour_split). `}
def share_mono_step (e : Bool) (ox oy : Option Bool) (t : Bool) (a b : Nat)
  (h0 : (u : Bool) → Id (Option Bool) ox (some. u)
        → Id (Option Bool) oy (some. u)) (ih : Le a b)
  : Le (tally (band e (holds Bool bool_recipients ox t)) a)
      (tally (band e (holds Bool bool_recipients oy t)) b)
  ≔ match ox [
| none. ↦ match e [
  | true. ↦
      le_trans a b (tally (holds Bool bool_recipients oy t) b) ih
        (le_tally_self (holds Bool bool_recipients oy t) b)
  | false. ↦ ih]
| some. u ↦
    tr (Option Bool)
      (o ↦
       Le (tally (band e (holds Bool bool_recipients (some. u) t)) a)
         (tally (band e (holds Bool bool_recipients o t)) b)) (some. u) oy
      (inv (Option Bool) oy (some. u) (h0 u (refl (some. u : Option Bool))))
      (tally_mono (band e (beq u t)) a b ih)]

def partial_share_mono (N k : Nat) (c : BeadString N k)
  (x y : PartialAllocation N Bool) (j : Fin k) (t : Bool)
  (h : Extends Bool N x y)
  : Le (partial_share Bool bool_recipients N k c x j t)
      (partial_share Bool bool_recipients N k c y j t)
  ≔ match N [
| zero. ↦ ()
| suc. N ↦
    share_mono_step (fin_eqb k (c none.) j) (x none.) (y none.) t
      (partial_share Bool bool_recipients N k (i ↦ c (some. i))
         (i ↦ x (some. i)) j t)
      (partial_share Bool bool_recipients N k (i ↦ c (some. i))
         (i ↦ y (some. i)) j t) (h none.)
      (partial_share_mono N k (i ↦ c (some. i)) (i ↦ x (some. i))
         (i ↦ y (some. i)) j t (i ↦ h (some. i)))]

def is_none_b (o : Option Bool) : Bool ≔ match o [
| none. ↦ true.
| some. _ ↦ false.]

def unassigned_count (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (j : Fin k)
  : Nat
  ≔ match N [
| zero. ↦ zero.
| suc. N ↦
    tally (band (fin_eqb k (c none.) j) (is_none_b (x none.)))
      (unassigned_count N k (i ↦ c (some. i)) (i ↦ x (some. i)) j)]

def right_bump (a p q u : Nat) (ih : Id Nat a (nat_add (nat_add p q) u))
  : Id Nat (suc. a) (nat_add (suc. (nat_add p q)) u)
  ≔ cat Nat (suc. a) (suc. (nat_add (nat_add p q) u))
      (nat_add (suc. (nat_add p q)) u) (suc. ih)
      (inv Nat (nat_add (suc. (nat_add p q)) u)
         (suc. (nat_add (nat_add p q) u))
         (nat_add_suc_left (nat_add p q) u))

def left_bump (a p q u : Nat) (ih : Id Nat a (nat_add (nat_add p q) u))
  : Id Nat (suc. a) (nat_add (nat_add (suc. p) q) u)
  ≔ cat Nat (suc. a) (nat_add (suc. (nat_add p q)) u)
      (nat_add (nat_add (suc. p) q) u) (right_bump a p q u ih)
      (ap (r ↦ nat_add r u)
         (inv Nat (nat_add (suc. p) q) (suc. (nat_add p q))
            (nat_add_suc_left p q)))

def split_some (v t : Bool) (a p q u : Nat)
  (ih : Id Nat a (nat_add (nat_add p q) u))
  : Id Nat (suc. a)
      (nat_add (nat_add (tally (beq v t) p) (tally (beq v (bnot t)) q)) u)
  ≔ match v, t [
| true., true. ↦ left_bump a p q u ih
| true., false. ↦ right_bump a p q u ih
| false., true. ↦ right_bump a p q u ih
| false., false. ↦ left_bump a p q u ih]

def split_step (e : Bool) (o : Option Bool) (t : Bool) (a p q u : Nat)
  (ih : Id Nat a (nat_add (nat_add p q) u))
  : Id Nat (tally e a)
      (nat_add
         (nat_add (tally (band e (holds Bool bool_recipients o t)) p)
            (tally (band e (holds Bool bool_recipients o (bnot t))) q))
         (tally (band e (is_none_b o)) u))
  ≔ match e [
| false. ↦ ih
| true. ↦ match o [ none. ↦ suc. ih | some. v ↦ split_some v t a p q u ih ]]

def colour_split (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (j : Fin k) (t : Bool)
  : Id Nat (colour_count N k c j)
      (nat_add
         (nat_add (partial_share Bool bool_recipients N k c x j t)
            (partial_share Bool bool_recipients N k c x j (bnot t)))
         (unassigned_count N k c x j))
  ≔ match N [
| zero. ↦ refl zero.
| suc. N ↦
    split_step (fin_eqb k (c none.) j) (x none.) t
      (colour_count N k (i ↦ c (some. i)) j)
      (partial_share Bool bool_recipients N k (i ↦ c (some. i))
         (i ↦ x (some. i)) j t)
      (partial_share Bool bool_recipients N k (i ↦ c (some. i))
         (i ↦ x (some. i)) j (bnot t))
      (unassigned_count N k (i ↦ c (some. i)) (i ↦ x (some. i)) j)
      (colour_split N k (i ↦ c (some. i)) (i ↦ x (some. i)) j t)]

def shares_le (N k : Nat) (c : BeadString N k)
  (y : PartialAllocation N Bool) (j : Fin k) (t : Bool)
  : Le
      (nat_add (partial_share Bool bool_recipients N k c y j t)
         (partial_share Bool bool_recipients N k c y j (bnot t)))
      (colour_count N k c j)
  ≔
  let ps
    ≔ nat_add (partial_share Bool bool_recipients N k c y j t)
        (partial_share Bool bool_recipients N k c y j (bnot t)) in
  tr Nat (b ↦ Le ps b) (nat_add ps (unassigned_count N k c y j))
    (colour_count N k c j)
    (inv Nat (colour_count N k c j)
       (nat_add ps (unassigned_count N k c y j)) (colour_split N k c y j t))
    (le_add_right ps ps (unassigned_count N k c y j) (le_refl ps))

def majority_clash (N k : Nat) (c : BeadString N k)
  (x y : PartialAllocation N Bool) (below : Extends Bool N x y) (j : Fin k)
  (t : Bool)
  (mx : IsTrue
          (more_than_half (partial_share Bool bool_recipients N k c x j t)
             (colour_count N k c j)))
  (my : IsTrue
          (more_than_half
             (partial_share Bool bool_recipients N k c y j (bnot t))
             (colour_count N k c j)))
  : Empty
  ≔
  let a ≔ colour_count N k c j in
  let p ≔ partial_share Bool bool_recipients N k c x j t in
  let q ≔ partial_share Bool bool_recipients N k c y j (bnot t) in
  double_clash a p (partial_share Bool bool_recipients N k c y j t) q
    (decide_sound (Le (suc. a) (nat_add p p))
       (Not (Le (suc. a) (nat_add p p))) (le_dec (suc. a) (nat_add p p)) mx)
    (decide_sound (Le (suc. a) (nat_add q q))
       (Not (Le (suc. a) (nat_add q q))) (le_dec (suc. a) (nat_add q q)) my)
    (partial_share_mono N k c x y j t below) (shares_le N k c y j t)

{` The completion. An unassigned bead of colour j goes to big j while
big j still needs beads of colour j (need j > 0), and to the other
recipient after that. `}
def fill_bead (b : Bool) (r : Nat) : Bool ≔ match r [
| zero. ↦ bnot b
| suc. _ ↦ b]

def fill_need (k : Nat) (c0 : Fin k) (need : Fin k → Nat) : Fin k → Nat
  ≔ j ↦ bool_case Nat (fin_eqb k c0 j) (nat_pred (need j)) (need j)

def fill (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool) (need : Fin k → Nat)
  : Allocation N Bool
  ≔ match N [
| zero. ↦ empty_allocation Bool
| suc. N ↦
    fill_step N k (c none.) (i ↦ c (some. i)) big (x none.)
      (i ↦ x (some. i)) need]

and fill_step (n k : Nat) (c0 : Fin k) (cs : BeadString n k)
  (big : Fin k → Bool) (o : Option Bool) (xs : PartialAllocation n Bool)
  (need : Fin k → Nat)
  : Allocation (suc. n) Bool
  ≔ match o [
| some. t ↦ vcons Bool n t (fill n k cs big xs need)
| none. ↦
    vcons Bool n (fill_bead (big c0) (need c0))
      (fill n k cs big xs (fill_need k c0 need))]

def fill_head (n k : Nat) (c0 : Fin k) (cs : BeadString n k)
  (big : Fin k → Bool) (o : Option Bool) (xs : PartialAllocation n Bool)
  (need : Fin k → Nat) (t : Bool) (e : Id (Option Bool) o (some. t))
  : Id (Option Bool) (some. (fill_step n k c0 cs big o xs need none.))
      (some. t)
  ≔ match o [ none. ↦ match no_none_eq_some Bool t e [ ] | some. _ ↦ e ]

def fill_agrees_at (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool) (need : Fin k → Nat) (i : Fin N)
  (t : Bool) (e : Id (Option Bool) (x i) (some. t))
  : Id (Option Bool) (some. (fill N k c big x need i)) (some. t)
  ≔ match N [
| zero. ↦ match i [ ]
| suc. N ↦ match i [
  | none. ↦
      fill_head N k (c none.) (j ↦ c (some. j)) big (x none.)
        (j ↦ x (some. j)) need t e
  | some. i ↦
      fill_tail N k (c none.) (j ↦ c (some. j)) big (x none.)
        (j ↦ x (some. j)) need i t e]]

and fill_tail (n k : Nat) (c0 : Fin k) (cs : BeadString n k)
  (big : Fin k → Bool) (o : Option Bool) (xs : PartialAllocation n Bool)
  (need : Fin k → Nat) (i : Fin n) (t : Bool)
  (e : Id (Option Bool) (xs i) (some. t))
  : Id (Option Bool) (some. (fill_step n k c0 cs big o xs need (some. i)))
      (some. t)
  ≔ match o [
| some. _ ↦ fill_agrees_at n k cs big xs need i t e
| none. ↦ fill_agrees_at n k cs big xs (fill_need k c0 need) i t e]

def fill_agrees (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool) (need : Fin k → Nat)
  : Completes Bool N x (fill N k c big x need)
  ≔ i t e ↦ fill_agrees_at N k c big x need i t e

def take_step (b : Bool) (r s p u : Nat) (h : Le r (suc. u))
  (ih : Le (nat_pred r) u → Id Nat s (nat_add p (nat_pred r)))
  : Id Nat (tally (beq (fill_bead b r) b) s) (nat_add p r)
  ≔ match r [
| zero. ↦
    cat Nat (tally (beq (bnot b) b) s) s p
      (ap (v ↦ tally v s) (beq_bnot_self b)) (ih ())
| suc. r ↦
    cat Nat (tally (beq b b) s) (suc. s) (suc. (nat_add p r))
      (ap (v ↦ tally v s) (beq_self b)) (suc. (ih h))]

def fill_share_step (n k : Nat) (c0 : Fin k) (cs : BeadString n k)
  (big : Fin k → Bool) (o : Option Bool) (xs : PartialAllocation n Bool)
  (need : Fin k → Nat) (j : Fin k) (e : Bool)
  (ce : IsTrue e → Id (Fin k) c0 j) (he : Id Bool (fin_eqb k c0 j) e)
  (h : Le (need j)
         (tally (band e (is_none_b o)) (unassigned_count n k cs xs j)))
  (ih : (need' : Fin k → Nat) → Le (need' j) (unassigned_count n k cs xs j)
        → Id Nat
            (share Bool bool_recipients n k cs (fill n k cs big xs need') j
               (big j))
            (nat_add
               (partial_share Bool bool_recipients n k cs xs j (big j))
               (need' j)))
  : Id Nat
      (tally
         (band e (beq (fill_step n k c0 cs big o xs need none.) (big j)))
         (share Bool bool_recipients n k cs
            (i ↦ fill_step n k c0 cs big o xs need (some. i)) j (big j)))
      (nat_add
         (tally (band e (holds Bool bool_recipients o (big j)))
            (partial_share Bool bool_recipients n k cs xs j (big j)))
         (need j))
  ≔
  let p ≔ partial_share Bool bool_recipients n k cs xs j (big j) in
  let u ≔ unassigned_count n k cs xs j in
  match o [
  | some. t ↦
      cat Nat
        (tally (band e (beq t (big j)))
           (share Bool bool_recipients n k cs (fill n k cs big xs need) j
              (big j)))
        (tally (band e (beq t (big j))) (nat_add p (need j)))
        (nat_add (tally (band e (beq t (big j))) p) (need j))
        (ap (tally (band e (beq t (big j))))
           (ih need (le_tally_false e (need j) u h)))
        (tally_add (band e (beq t (big j))) p (need j))
  | none. ↦
      let s
        ≔ share Bool bool_recipients n k cs
            (fill n k cs big xs (fill_need k c0 need)) j (big j) in
      let q
        : Id Nat (fill_need k c0 need j)
            (bool_case Nat e (nat_pred (need j)) (need j))
        ≔ ap (b ↦ bool_case Nat b (nat_pred (need j)) (need j)) he in
      match e [
      | false. ↦
          cat Nat s (nat_add p (fill_need k c0 need j))
            (nat_add p (need j))
            (ih (fill_need k c0 need)
               (tr Nat (r ↦ Le r u) (need j) (fill_need k c0 need j)
                  (inv Nat (fill_need k c0 need j) (need j) q) h))
            (ap (nat_add p) q)
      | true. ↦
          let pc ≔ ce () in
          cat Nat (tally (beq (fill_bead (big c0) (need c0)) (big j)) s)
            (tally (beq (fill_bead (big j) (need j)) (big j)) s)
            (nat_add p (need j))
            (ap (b ↦ tally (beq b (big j)) s)
               (cat Bool (fill_bead (big c0) (need c0))
                  (fill_bead (big j) (need c0))
                  (fill_bead (big j) (need j))
                  (ap (b ↦ fill_bead b (need c0)) (ap big pc))
                  (ap (r ↦ fill_bead (big j) r) (ap need pc))))
            (take_step (big j) (need j) s p u h
               (h' ↦
                cat Nat s (nat_add p (fill_need k c0 need j))
                  (nat_add p (nat_pred (need j)))
                  (ih (fill_need k c0 need)
                     (tr Nat (r ↦ Le r u) (nat_pred (need j))
                        (fill_need k c0 need j)
                        (inv Nat (fill_need k c0 need j)
                           (nat_pred (need j)) q) h')) (ap (nat_add p) q)))]]

def fill_share (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool) (need : Fin k → Nat) (j : Fin k)
  (h : Le (need j) (unassigned_count N k c x j))
  : Id Nat
      (share Bool bool_recipients N k c (fill N k c big x need) j (big j))
      (nat_add (partial_share Bool bool_recipients N k c x j (big j))
         (need j))
  ≔ match N [
| zero. ↦ le_zero_add (need j) h
| suc. N ↦
    fill_share_step N k (c none.) (i ↦ c (some. i)) big (x none.)
      (i ↦ x (some. i)) need j (fin_eqb k (c none.) j)
      (fin_id_from_eqb k (c none.) j) (refl (fin_eqb k (c none.) j)) h
      (need' h' ↦
       fill_share N k (i ↦ c (some. i)) big (i ↦ x (some. i)) need' j h')]

def completion_need (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool) (j : Fin k)
  : Nat
  ≔ nat_sub (half_up (colour_count N k c j))
      (partial_share Bool bool_recipients N k c x j (big j))

def completion (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool)
  : Allocation N Bool
  ≔ fill N k c big x (completion_need N k c big x)

def completion_at (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool)
  (nm : (j : Fin k) (t : Bool)
        → Le
            (nat_add (partial_share Bool bool_recipients N k c x j t)
               (partial_share Bool bool_recipients N k c x j t))
            (colour_count N k c j)) (j : Fin k)
  : Prod
      (Id Nat
         (share Bool bool_recipients N k c (completion N k c big x) j
            (big j)) (half_up (colour_count N k c j)))
      (Id Nat
         (share Bool bool_recipients N k c (completion N k c big x) j
            (bnot (big j))) (half (colour_count N k c j)))
  ≔
  let a ≔ colour_count N k c j in
  let p ≔ partial_share Bool bool_recipients N k c x j (big j) in
  let z ≔ completion N k c big x in
  let hb
    : Id Nat (share Bool bool_recipients N k c z j (big j)) (half_up a)
    ≔ cat Nat (share Bool bool_recipients N k c z j (big j))
        (nat_add p (nat_sub (half_up a) p)) (half_up a)
        (fill_share N k c big x (completion_need N k c big x) j
           (need_bound a p
              (partial_share Bool bool_recipients N k c x j (bnot (big j)))
              (unassigned_count N k c x j) (colour_split N k c x j (big j))
              (nm j (big j)) (nm j (bnot (big j)))))
        (need_sum a p (nm j (big j))) in
  (hb,
   other_share (share Bool bool_recipients N k c z j (big j))
     (share Bool bool_recipients N k c z j (bnot (big j))) a hb
     (colour_count_shares N k c z j (big j)))

{` A partial allocation with no label. `}
def palvolgyi_none (N k : Nat) (x : PartialAllocation N Bool)
  (l : Option (Prod (Fin k) Bool))
  (e : Id (Option (Prod Nat Bool))
         (palvolgyi_label_step Bool bool_recipients N k x l) none.)
  : Prod (Id (Option (Prod (Fin k) Bool)) l none.)
      (Id (Option (Prod Nat Bool)) (cut_label Bool bool_recipients N k x)
         none.)
  ≔ match l [
| none. ↦ (refl (none. : Option (Prod (Fin k) Bool)), e)
| some. l ↦
  match
    no_some_eq_none (Prod Nat Bool) (suc. (fin_val k (l .fst)), l .snd) e [ ]]

def cut_none (b : Bool) (m : Nat) (s : Option Bool)
  (e : Id (Option (Prod Nat Bool)) (cut_label_step Bool b m s) none.)
  (v : Bool) (hs : Id (Option Bool) s (some. v))
  : IsTrue (bnot b)
  ≔ match b [
| false. ↦ ()
| true. ↦ match s [
  | none. ↦ match no_none_eq_some Bool v hs [ ]
  | some. t ↦ match no_some_eq_none (Prod Nat Bool) (m, t) e [ ]]]

def not_from_decide_false (A : Type) (u : Sum A (Not A))
  (h : IsTrue (bnot (decide A (Not A) u)))
  : Not A
  ≔ match u [ inl. _ ↦ match h [ ] | inr. q ↦ q ]

def first_sign_head (n : Nat) (o : Option Bool) (xs : Fin n → Option Bool)
  (b : Bool) (e : Id (Option Bool) o (some. b))
  : Pair Bool
      (s ↦
       Id (Option Bool) (first_sign_step Bool bool_recipients n o xs)
         (some. s))
  ≔ match o [
| none. ↦ match no_none_eq_some Bool b e [ ]
| some. t ↦ (t, refl (some. t : Option Bool))]

def first_sign_tail (n : Nat) (o : Option Bool) (xs : Fin n → Option Bool)
  (ih : Pair Bool
          (s ↦
           Id (Option Bool) (first_sign Bool bool_recipients n xs)
             (some. s)))
  : Pair Bool
      (s ↦
       Id (Option Bool) (first_sign_step Bool bool_recipients n o xs)
         (some. s))
  ≔ match o [
| none. ↦ (bnot (ih .fst), ap (option_map Bool Bool bnot) (ih .snd))
| some. t ↦ (t, refl (some. t : Option Bool))]

def first_sign_at (N : Nat) (x : PartialAllocation N Bool) (i : Fin N)
  (b : Bool) (e : Id (Option Bool) (x i) (some. b))
  : Pair Bool
      (s ↦ Id (Option Bool) (first_sign Bool bool_recipients N x) (some. s))
  ≔ match N [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ first_sign_head n (x none.) (j ↦ x (some. j)) b e
  | some. i ↦
      first_sign_tail n (x none.) (j ↦ x (some. j))
        (first_sign_at n (j ↦ x (some. j)) i b e)]]

def completion_good (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (x : PartialAllocation N Bool) (nz : Nonzero N x)
  (e : Id (Option (Prod Nat Bool))
         (palvolgyi_label Bool bool_recipients N k c x) none.)
  : Good N k c big (completion N k c big x)
  ≔
  let pn
    ≔ palvolgyi_none N k x (colour_label Bool bool_recipients N k c x) e in
  let sg ≔ first_sign_at N x (nz .fst) (nz .snd .fst) (nz .snd .snd) in
  let mx ≔ max_cuts Bool bool_recipients N x in
  let mle : Le mx k
    ≔ lt_from_not_le (suc. k) mx
        (not_from_decide_false (Le (suc. k) mx) (le_dec (suc. k) mx)
           (cut_none
              (decide (Le (suc. k) mx) (Not (Le (suc. k) mx))
                 (le_dec (suc. k) mx)) mx
              (first_sign Bool bool_recipients N x) (pn .snd) (sg .fst)
              (sg .snd))) in
  (j ↦ completion_at N k c big x (no_majority N k c x (pn .fst)) j,
   le_trans (cuts Bool bool_recipients N (completion N k c big x)) mx k
     (cuts_le_max_cuts N x (completion N k c big x)
        (fill_agrees N k c big x (completion_need N k c big x))) mle)

{` If no allocation passes, every partial allocation that assigns a bead
is labelled, and the labelling is antipodal. `}
def labelled_from_no (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (no : (z : Allocation N Bool) → Not (Good N k c big z))
  (x : PartialAllocation N Bool) (nz : Nonzero N x)
  : Not
      (Id (Option (Prod Nat Bool))
         (palvolgyi_label Bool bool_recipients N k c x) none.)
  ≔ e ↦ no (completion N k c big x) (completion_good N k c big x nz e)

def sign_neg_map (o : Option Bool)
  : Id (Option Bool) (sign_neg o) (option_map Bool Bool bnot o)
  ≔ match o [
| none. ↦ refl (none. : Option Bool)
| some. b ↦ refl (some. (bnot b) : Option Bool)]

def sv_neg_swap (N : Nat) (x : PartialAllocation N Bool)
  : Id (PartialAllocation N Bool) (sv_neg N x)
      (swap_partial Bool bool_recipients N x)
  ≔ funext (Fin N) (Option Bool) (sv_neg N x)
      (swap_partial Bool bool_recipients N x) (i ↦ sign_neg_map (x i))

def label_of_bnot (m : Nat) (o : Option (Prod Nat Bool))
  (h : Not (Id (Option (Prod Nat Bool)) o none.))
  : Id (Label (suc. m)) (label_of m (option_label_bnot Nat o))
      (label_neg (suc. m) (label_of m o))
  ≔ match o [
| none. ↦ match h (refl (none. : Option (Prod Nat Bool))) [ ]
| some. l ↦ refl (label_of m (some. (label_bnot Nat l)))]

def split_label_anti (m k : Nat) (c : BeadString (suc. (suc. m)) k)
  (labelled : (x : PartialAllocation (suc. (suc. m)) Bool) →
              Nonzero (suc. (suc. m)) x
              → Not
                  (Id (Option (Prod Nat Bool))
                     (palvolgyi_label Bool bool_recipients (suc. (suc. m))
                        k c x) none.))
  : Antipodal (suc. (suc. m)) (suc. m) (split_label m k c)
  ≔ x nz ↦
  let lab ≔ palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c in
  cat (Label (suc. m)) (label_of m (lab (sv_neg (suc. (suc. m)) x)))
    (label_of m (option_label_bnot Nat (lab x)))
    (label_neg (suc. m) (label_of m (lab x)))
    (ap (label_of m)
       (cat (Option (Prod Nat Bool)) (lab (sv_neg (suc. (suc. m)) x))
          (lab (swap_partial Bool bool_recipients (suc. (suc. m)) x))
          (option_label_bnot Nat (lab x))
          (ap lab (sv_neg_swap (suc. (suc. m)) x))
          (inv (Option (Prod Nat Bool)) (option_label_bnot Nat (lab x))
             (lab (swap_partial Bool bool_recipients (suc. (suc. m)) x))
             (palvolgyi_label_equivariant (suc. (suc. m)) k c x))))
    (label_of_bnot m (lab x) (labelled x nz))

{` What a label says: a colour of which the recipient holds more than
half, or M ≥ k + 1 with the sign σ. `}
def LabelView (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (l : Prod Nat Bool)
  : Type
  ≔ Sum
      (Pair (Fin k)
         (j ↦
          Prod (Id Nat (l .fst) (suc. (fin_val k j)))
            (IsTrue
               (more_than_half
                  (partial_share Bool bool_recipients N k c x j (l .snd))
                  (colour_count N k c j)))))
      (Prod
         (Prod (Id Nat (l .fst) (max_cuts Bool bool_recipients N x))
            (Le (suc. k) (max_cuts Bool bool_recipients N x)))
         (Id (Option Bool) (first_sign Bool bool_recipients N x)
            (some. (l .snd))))

def cut_some (b : Bool) (m : Nat) (s : Option Bool) (l : Prod Nat Bool)
  (e : Id (Option (Prod Nat Bool)) (cut_label_step Bool b m s) (some. l))
  : Prod (IsTrue b)
      (Prod (Id Nat (l .fst) m) (Id (Option Bool) s (some. (l .snd))))
  ≔ match b [
| false. ↦ match no_none_eq_some (Prod Nat Bool) l e [ ]
| true. ↦ match s [
  | none. ↦ match no_none_eq_some (Prod Nat Bool) l e [ ]
  | some. t ↦
      let p ≔ some_injective (Prod Nat Bool) (m, t) l e in
      ((), (inv Nat m (l .fst) (p .fst), some. (p .snd)))]]

def label_view_step (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (l : Prod Nat Bool)
  (cl : Option (Prod (Fin k) Bool))
  (hcl : Id (Option (Prod (Fin k) Bool))
           (colour_label Bool bool_recipients N k c x) cl)
  (e : Id (Option (Prod Nat Bool))
         (palvolgyi_label_step Bool bool_recipients N k x cl) (some. l))
  : LabelView N k c x l
  ≔ match cl [
| some. jt ↦
    let p
      ≔ some_injective (Prod Nat Bool)
          (suc. (fin_val k (jt .fst)), jt .snd) l e in
    inl.
      (jt .fst,
       (inv Nat (suc. (fin_val k (jt .fst))) (l .fst) (p .fst),
        tr Bool
          (t ↦
           IsTrue
             (more_than_half
                (partial_share Bool bool_recipients N k c x (jt .fst) t)
                (colour_count N k c (jt .fst)))) (jt .snd) (l .snd)
          (p .snd) (colour_label_sound N k c x jt hcl)))
| none. ↦
    let mx ≔ max_cuts Bool bool_recipients N x in
    let q
      ≔ cut_some
          (decide (Le (suc. k) mx) (Not (Le (suc. k) mx))
             (le_dec (suc. k) mx)) mx (first_sign Bool bool_recipients N x)
          l e in
    inr.
      ((q .snd .fst,
        decide_sound (Le (suc. k) mx) (Not (Le (suc. k) mx))
          (le_dec (suc. k) mx) (q .fst)),
       q .snd .snd)]

def label_view (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool) (l : Prod Nat Bool)
  (e : Id (Option (Prod Nat Bool))
         (palvolgyi_label Bool bool_recipients N k c x) (some. l))
  : LabelView N k c x l
  ≔ label_view_step N k c x l (colour_label Bool bool_recipients N k c x)
      (refl (colour_label Bool bool_recipients N k c x)) e

def view_bound (m k : Nat) (c : BeadString (suc. (suc. m)) k) (hk : Le k m)
  (x : PartialAllocation (suc. (suc. m)) Bool) (l : Prod Nat Bool)
  (v : LabelView (suc. (suc. m)) k c x l)
  : Le (nat_pred (l .fst)) m
  ≔ match v [
| inl. w ↦
    tr Nat (u ↦ Le u m) (fin_val k (w .fst)) (nat_pred (l .fst))
      (inv Nat (nat_pred (l .fst)) (fin_val k (w .fst))
         (ap nat_pred (w .snd .fst)))
      (le_trans (fin_val k (w .fst)) k m
         (le_trans (fin_val k (w .fst)) (suc. (fin_val k (w .fst))) k
            (le_suc (fin_val k (w .fst))) (fin_val_lt k (w .fst))) hk)
| inr. w ↦
    tr Nat (u ↦ Le u m)
      (nat_pred (max_cuts Bool bool_recipients (suc. (suc. m)) x))
      (nat_pred (l .fst))
      (inv Nat (nat_pred (l .fst))
         (nat_pred (max_cuts Bool bool_recipients (suc. (suc. m)) x))
         (ap nat_pred (w .fst .fst)))
      (pred_le (max_cuts Bool bool_recipients (suc. (suc. m)) x) m
         (nat_sub_le (suc. m)
            (mismatches Bool bool_recipients (suc. (suc. m)) none. x)))]

{` No complementary edge. `}
def mixed_clash (k : Nat) (j : Fin k) (mv : Nat) (hm : Le (suc. k) mv)
  (e : Id Nat (nat_pred mv) (fin_val k j))
  : Empty
  ≔ no_suc_le_self (fin_val k j)
      (tr Nat (u ↦ Le (suc. (fin_val k j)) u) (nat_pred mv) (fin_val k j) e
         (le_trans (suc. (fin_val k j)) k (nat_pred mv) (fin_val_lt k j)
            (le_pred k mv hm)))

def cut_clash (m k : Nat) (x y : PartialAllocation (suc. (suc. m)) Bool)
  (below : Extends Bool (suc. (suc. m)) x y) (lx ly : Prod Nat Bool)
  (ex : Id Nat (lx .fst) (max_cuts Bool bool_recipients (suc. (suc. m)) x))
  (kx : Le (suc. k) (max_cuts Bool bool_recipients (suc. (suc. m)) x))
  (sx : Id (Option Bool)
          (first_sign Bool bool_recipients (suc. (suc. m)) x)
          (some. (lx .snd)))
  (ey : Id Nat (ly .fst) (max_cuts Bool bool_recipients (suc. (suc. m)) y))
  (ky : Le (suc. k) (max_cuts Bool bool_recipients (suc. (suc. m)) y))
  (sy : Id (Option Bool)
          (first_sign Bool bool_recipients (suc. (suc. m)) y)
          (some. (ly .snd)))
  (idx : Id Nat (nat_pred (ly .fst)) (nat_pred (lx .fst)))
  (sgn : Id Bool (ly .snd) (bnot (lx .snd)))
  : Empty
  ≔
  let mx ≔ max_cuts Bool bool_recipients (suc. (suc. m)) x in
  let my ≔ max_cuts Bool bool_recipients (suc. (suc. m)) y in
  let em : Id Nat my mx
    ≔ pred_injective my mx (le_trans 1 (suc. k) my () ky)
        (le_trans 1 (suc. k) mx () kx)
        (cat Nat (nat_pred my) (nat_pred (ly .fst)) (nat_pred mx)
           (ap nat_pred (inv Nat (ly .fst) my ey))
           (cat Nat (nat_pred (ly .fst)) (nat_pred (lx .fst)) (nat_pred mx)
              idx (ap nat_pred ex))) in
  let st : Id Bool (ly .snd) (lx .snd)
    ≔ some_injective Bool (ly .snd) (lx .snd)
        (cat (Option Bool) (some. (ly .snd))
           (first_sign Bool bool_recipients (suc. (suc. m)) y)
           (some. (lx .snd))
           (inv (Option Bool)
              (first_sign Bool bool_recipients (suc. (suc. m)) y)
              (some. (ly .snd)) sy)
           (sign_from_max_cuts_eq (suc. m) x y below em (lx .snd) sx)) in
  no_bnot_eq_self (lx .snd)
    (cat Bool (bnot (lx .snd)) (ly .snd) (lx .snd)
       (inv Bool (ly .snd) (bnot (lx .snd)) sgn) st)

def edge_absurd (m k : Nat) (c : BeadString (suc. (suc. m)) k)
  (x y : PartialAllocation (suc. (suc. m)) Bool)
  (below : Extends Bool (suc. (suc. m)) x y) (lx ly : Prod Nat Bool)
  (vx : LabelView (suc. (suc. m)) k c x lx)
  (vy : LabelView (suc. (suc. m)) k c y ly)
  (idx : Id Nat (nat_pred (ly .fst)) (nat_pred (lx .fst)))
  (sgn : Id Bool (ly .snd) (bnot (lx .snd)))
  : Empty
  ≔ match vx [
| inl. wx ↦ match vy [
  | inl. wy ↦
      let fv : Id Nat (fin_val k (wy .fst)) (fin_val k (wx .fst))
        ≔ cat Nat (fin_val k (wy .fst)) (nat_pred (ly .fst))
            (fin_val k (wx .fst))
            (ap nat_pred
               (inv Nat (ly .fst) (suc. (fin_val k (wy .fst)))
                  (wy .snd .fst)))
            (cat Nat (nat_pred (ly .fst)) (nat_pred (lx .fst))
               (fin_val k (wx .fst)) idx (ap nat_pred (wx .snd .fst))) in
      majority_clash (suc. (suc. m)) k c x y below (wx .fst) (lx .snd)
        (wx .snd .snd)
        (tr Bool
           (t ↦
            IsTrue
              (more_than_half
                 (partial_share Bool bool_recipients (suc. (suc. m)) k c y
                    (wx .fst) t)
                 (colour_count (suc. (suc. m)) k c (wx .fst)))) (ly .snd)
           (bnot (lx .snd)) sgn
           (tr (Fin k)
              (j ↦
               IsTrue
                 (more_than_half
                    (partial_share Bool bool_recipients (suc. (suc. m)) k c
                       y j (ly .snd)) (colour_count (suc. (suc. m)) k c j)))
              (wy .fst) (wx .fst)
              (fin_val_injective k (wy .fst) (wx .fst) fv) (wy .snd .snd)))
  | inr. wy ↦
      mixed_clash k (wx .fst)
        (max_cuts Bool bool_recipients (suc. (suc. m)) y) (wy .fst .snd)
        (cat Nat
           (nat_pred (max_cuts Bool bool_recipients (suc. (suc. m)) y))
           (nat_pred (lx .fst)) (fin_val k (wx .fst))
           (cat Nat
              (nat_pred (max_cuts Bool bool_recipients (suc. (suc. m)) y))
              (nat_pred (ly .fst)) (nat_pred (lx .fst))
              (ap nat_pred
                 (inv Nat (ly .fst)
                    (max_cuts Bool bool_recipients (suc. (suc. m)) y)
                    (wy .fst .fst))) idx) (ap nat_pred (wx .snd .fst)))]
| inr. wx ↦ match vy [
  | inl. wy ↦
      mixed_clash k (wy .fst)
        (max_cuts Bool bool_recipients (suc. (suc. m)) x) (wx .fst .snd)
        (cat Nat
           (nat_pred (max_cuts Bool bool_recipients (suc. (suc. m)) x))
           (nat_pred (ly .fst)) (fin_val k (wy .fst))
           (cat Nat
              (nat_pred (max_cuts Bool bool_recipients (suc. (suc. m)) x))
              (nat_pred (lx .fst)) (nat_pred (ly .fst))
              (ap nat_pred
                 (inv Nat (lx .fst)
                    (max_cuts Bool bool_recipients (suc. (suc. m)) x)
                    (wx .fst .fst)))
              (inv Nat (nat_pred (ly .fst)) (nat_pred (lx .fst)) idx))
           (ap nat_pred (wy .snd .fst)))
  | inr. wy ↦
      cut_clash m k x y below lx ly (wx .fst .fst) (wx .fst .snd) (wx .snd)
        (wy .fst .fst) (wy .fst .snd) (wy .snd) idx sgn]]

def edge_with_labels (m k : Nat) (c : BeadString (suc. (suc. m)) k)
  (big : Fin k → Bool) (hk : Le k m)
  (no : (z : Allocation (suc. (suc. m)) Bool)
        → Not (Good (suc. (suc. m)) k c big z))
  (x y : PartialAllocation (suc. (suc. m)) Bool)
  (nzx : Nonzero (suc. (suc. m)) x) (below : SvExtends (suc. (suc. m)) x y)
  (opp : Id (Label (suc. m)) (split_label m k c y)
           (label_neg (suc. m) (split_label m k c x)))
  (ox : Option (Prod Nat Bool))
  (ex : Id (Option (Prod Nat Bool))
          (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c x) ox)
  (oy : Option (Prod Nat Bool))
  (ey : Id (Option (Prod Nat Bool))
          (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c y) oy)
  : Empty
  ≔ match ox [
| none. ↦ labelled_from_no (suc. (suc. m)) k c big no x nzx ex
| some. lx ↦ match oy [
  | none. ↦
      labelled_from_no (suc. (suc. m)) k c big no y
        (nonzero_extends (suc. (suc. m)) x y below nzx) ey
  | some. ly ↦
      let opp'
        : Id (Label (suc. m)) (fin_clamp m (nat_pred (ly .fst)), ly .snd)
            (fin_clamp m (nat_pred (lx .fst)), bnot (lx .snd))
        ≔ cat (Label (suc. m)) (fin_clamp m (nat_pred (ly .fst)), ly .snd)
            (split_label m k c y)
            (fin_clamp m (nat_pred (lx .fst)), bnot (lx .snd))
            (inv (Label (suc. m)) (split_label m k c y)
               (fin_clamp m (nat_pred (ly .fst)), ly .snd)
               (ap (label_of m) ey))
            (cat (Label (suc. m)) (split_label m k c y)
               (label_neg (suc. m) (split_label m k c x))
               (fin_clamp m (nat_pred (lx .fst)), bnot (lx .snd)) opp
               (ap (o ↦ label_neg (suc. m) (label_of m o)) ex)) in
      let vx ≔ label_view (suc. (suc. m)) k c x lx ex in
      let vy ≔ label_view (suc. (suc. m)) k c y ly ey in
      edge_absurd m k c x y below lx ly vx vy
        (index_injective m (nat_pred (ly .fst)) (nat_pred (lx .fst))
           (view_bound m k c hk y ly vy) (view_bound m k c hk x lx vx)
           (opp' .fst)) (opp' .snd)]]

{` The search does not fail. `}
def tucker_main (m k : Nat) (c : BeadString (suc. (suc. m)) k)
  (big : Fin k → Bool)
  (no : (z : Allocation (suc. (suc. m)) Bool)
        → Not (Good (suc. (suc. m)) k c big z)) (hk : Le k m)
  : Empty
  ≔
  let edge
    ≔ tucker_octahedral (suc. m) (split_label m k c)
        (split_label_anti m k c
           (labelled_from_no (suc. (suc. m)) k c big no)) in
  edge_with_labels m k c big hk no (edge .low) (edge .high) (edge .nonzero)
    (edge .below) (edge .opposite)
    (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c (edge .low))
    (refl
       (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c
          (edge .low)))
    (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c (edge .high))
    (refl
       (palvolgyi_label Bool bool_recipients (suc. (suc. m)) k c
          (edge .high)))

def tucker_refutes (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  (no : (z : Allocation N Bool) → Not (Good N k c big z))
  (h : Le (suc. k) (nat_pred N))
  : Empty
  ≔ match N [
| zero. ↦ h
| suc. n ↦ match n [ zero. ↦ h | suc. m ↦ tucker_main m k c big no h ]]

def search_never_fails (N k : Nat) (c : BeadString N k)
  (big : Fin k → Bool)
  (no : (z : Allocation N Bool) → Not (Good N k c big z))
  : Empty
  ≔ match le_dec (nat_pred N) k [
| inl. h ↦
    no (alternate Bool bool_recipients N k big c)
      (alternate_good N k c big h)
| inr. h ↦ tucker_refutes N k c big no (lt_from_not_le (nat_pred N) k h)]

{` The theorem. `}
def prescribed_split (N k : Nat) (c : BeadString N k) (big : Fin k → Bool)
  : PrescribedSplit N k c big
  ≔ match alloc_search N (Good N k c big) (good_dec N k c big) [
| inl. w ↦ (w .fst, w .snd .fst, w .snd .snd)
| inr. no ↦
    absurd (PrescribedSplit N k c big) (search_never_fails N k c big no)]

def fair_at (s : Bool → Nat) (a : Nat) (b : Bool)
  (p : Prod (Id Nat (s b) (half_up a)) (Id Nat (s (bnot b)) (half a)))
  (t : Bool)
  : Balanced (s t) a
  ≔ match b, t [
| true., true. ↦ balanced_from_halves (s true.) a (inr. (p .fst))
| true., false. ↦ balanced_from_halves (s false.) a (inl. (p .snd))
| false., false. ↦ balanced_from_halves (s false.) a (inr. (p .fst))
| false., true. ↦ balanced_from_halves (s true.) a (inl. (p .snd))]

def fair_from_prescribed (N k : Nat) (c : BeadString N k)
  (big : Fin k → Bool) (z : Allocation N Bool) (p : Prescribed N k c big z)
  : Fair Bool bool_recipients N k c z
  ≔ j t ↦
    fair_at (u ↦ share Bool bool_recipients N k c z j u)
      (colour_count N k c j) (big j) (p j) t

def fair_split (N k : Nat) (c : BeadString N k)
  : FairSplit Bool bool_recipients N k c k
  ≔
  let s ≔ prescribed_split N k c (_ ↦ true.) in
  (s .alloc,
   fair_from_prescribed N k c (_ ↦ true.) (s .alloc) (s .shares),
   s .few_cuts)

{` Examples, computed by the search: the string 0 0 1 1 1 0 of
allocations.ny with either recipient prescribed the larger shares, the
string 0 1 0 1 0, the string 0 1 2 0 1 2 0, and the block string
0 0 1 1 2 2 of optimality.ny, which needs k = 3 cuts. `}
def odd_string : BeadString 5 2
  ≔ beads 1 (cons. 0 (cons. 1 (cons. 0 (cons. 1 (cons. 0 nil.)))))

def three_colours : BeadString 7 3
  ≔ beads 2
      (cons. 0
         (cons. 1 (cons. 2 (cons. 0 (cons. 1 (cons. 2 (cons. 0 nil.)))))))

def block_three : BeadString 6 3
  ≔ beads 2
      (cons. 0 (cons. 0 (cons. 1 (cons. 1 (cons. 2 (cons. 2 nil.))))))

def split_examples
  : Prod
      (Id (List Bool)
         (to_list Bool 6 (fair_split 6 2 example_string .alloc))
         (cons. true.
            (cons. true.
               (cons. true.
                  (cons. true. (cons. false. (cons. false. nil.)))))))
      (Prod
         (Id (List Bool)
            (to_list Bool 6
               (prescribed_split 6 2 example_string (_ ↦ false.) .alloc))
            (cons. false.
               (cons. true.
                  (cons. true.
                     (cons. false. (cons. false. (cons. false. nil.)))))))
         (Prod
            (Id (List Bool)
               (to_list Bool 5
                  (prescribed_split 5 2 odd_string (_ ↦ true.) .alloc))
               (cons. true.
                  (cons. true.
                     (cons. true. (cons. false. (cons. false. nil.))))))
            (Prod
               (Id (List Bool)
                  (to_list Bool 7
                     (prescribed_split 7 3 three_colours (_ ↦ true.) .alloc))
                  (cons. true.
                     (cons. true.
                        (cons. true.
                           (cons. true.
                              (cons. false.
                                 (cons. false. (cons. false. nil.))))))))
               (Id (List Bool)
                  (to_list Bool 6
                     (prescribed_split 6 3 block_three (_ ↦ true.) .alloc))
                  (cons. true.
                     (cons. false.
                        (cons. false.
                           (cons. true. (cons. true. (cons. false. nil.))))))))))
  ≔ (refl _, (refl _, (refl _, (refl _, refl _))))

{` The numbers of cuts of these splits. `}
def split_cuts
  : Prod
      (Id Nat
         (cuts Bool bool_recipients 6
            (fair_split 6 2 example_string .alloc)) 1)
      (Prod
         (Id Nat
            (cuts Bool bool_recipients 6
               (prescribed_split 6 2 example_string (_ ↦ false.) .alloc)) 2)
         (Prod
            (Id Nat
               (cuts Bool bool_recipients 5
                  (prescribed_split 5 2 odd_string (_ ↦ true.) .alloc)) 1)
            (Prod
               (Id Nat
                  (cuts Bool bool_recipients 7
                     (prescribed_split 7 3 three_colours (_ ↦ true.) .alloc))
                  1)
               (Id Nat
                  (cuts Bool bool_recipients 6
                     (prescribed_split 6 3 block_three (_ ↦ true.) .alloc))
                  3))))
  ≔ (refl _, (refl _, (refl _, (refl _, refl _))))
