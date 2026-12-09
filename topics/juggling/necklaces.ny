{` Bounded patterns and Grassmann necklaces.

A siteswap a of period n = m + 1 is bounded when no throw exceeds n
(Bounded). Then no ball in the air at time t lands at t + n or later
(bounded_state), so the landing times in the state at t lie in
[t, t + n) and their residues tell them apart. For a valid bounded
pattern, the state at t, read as a set of residues, has as many elements
as there are balls, and over one period these sets form a Grassmann
necklace. Every Grassmann necklace arises from exactly one valid bounded
siteswap: the necklaces of type (k, n) correspond to the valid bounded
siteswaps with k balls. In the literature this is the correspondence of
Postnikov and of Knutson, Lam and Speyer between Grassmann necklaces and
bounded affine permutations; here the sets are read off the juggling
states.

Offsets. The offset from the residue x to the residue r is the number of
steps forward from x to r, below n (offset, offset_le, offset_iter,
offset_of_iter). It is 0 from x to x and m from x + 1 to x (offset_self,
offset_back). For r other than x, the offset from x is one more than the
offset from x + 1 (offset_succ).

The sets of a pattern. A set of residues is a function Fin n → Bool,
and fin_count counts its elements (subsets.ny). The set of the pattern
at time t holds r when a ball in the air at t lands at t + e, where e
is the offset from the residue of t to r, so that t + e has residue r
(pattern_set). It depends only on the residue of t
(pattern_set_from_zmod). For a valid bounded pattern it has balls m a t
elements (pattern_set_count): the states are 0 or 1, the offsets from a
residue are a bijection of the residues (offset_bijective), and no ball
lands n or more beats ahead. A residue other than that of t stays in the
set at t + 1 (pattern_step), by the step of states of siteswap.ny
(state_succ).

Necklaces. A Grassmann necklace of type (k, n) is a sequence of n sets
of residues, I_t for each residue t, each with k elements, such that
I_t \ {t} is contained in I_{t+1} (NecklaceOn, Necklace). This is a
proposition (necklace_on_is_prop), so the necklaces form a set
(necklace_is_set). The sets of a valid bounded pattern with k balls at
the times 0 to m form a necklace of type (k, n) (BoundedPattern,
necklace_sets, necklace_of).

One step of a necklace. If t is not in I_t, then I_{t+1} is I_t
(necklace_stays): it contains I_t, and both have k elements. If t is in
I_t, then I_{t+1} has an element j that is not in I_t \ {t} (New,
necklace_new). Then (I_t \ {t}) ∪ {j} is contained in I_{t+1} and also
has k elements, so it contains I_{t+1} (necklace_back), and j is unique
(necklace_new_unique). A new element at t needs t in I_t (new_in). This gives the definition by
cases: I_{t+1} = I_t when t is not in I_t, and
I_{t+1} = (I_t \ {t}) ∪ {j} for some j when t is in I_t (CasesAt,
CasesOn, NecklaceByCases). Given the sizes, the two definitions imply
each other (necklace_cases, necklace_from_cases). The definition by
cases is also a proposition, as such a j is new and so unique
(new_from_insert, cases_on_is_prop), so these necklaces form a set too
(necklace_cases_is_set). Going from one definition to the other and
back gives the same necklace (necklace_cases_necklace,
cases_necklace_cases), so the two types of necklaces are equivalent
(necklace_cases_equiv).

From necklaces to patterns. The throw at t is 0 when t is not in I_t
(pattern_of_out). Otherwise it is one more than the offset from t + 1 to
the new element j, found by a search (is_new, new_search, pattern_of,
pattern_of_in). So it is n when j is t, that is when t is also in
I_{t+1} (pattern_of_return), and the offset from t to j, (j − t) mod n,
when j is another residue (pattern_of_moved). It never exceeds n
(pattern_of_bounded).

The states of a necklace. For e below n, let N t e be 1 when the residue
of t + e is in the set at the residue of t, and 0 otherwise, and let it
be 0 for e from n on (neck_state). Each step of the necklace removes the
residue of t and adds the new element (necklace_transition), and the
residue e steps after that of t + 1 is the new element exactly when the
throw at t is e + 1 (throw_delta). So N follows the step of the states of the pattern
of the necklace: N (t + 1) e is N t (e + 1), plus 1 when the throw at
t is e + 1 (neck_state_succ, as state_succ of siteswap.ny). Two
solutions of this step that agree at a time t from the place d on agree
at time t + d (rec_agree). Here both vanish from the place n on, as the
pattern is bounded, so they agree at time t + n, and both depend only on
the residue of the time, so they agree at t: the states of the pattern
are those of the necklace (pattern_of_state).

Validity from the states. A siteswap whose states are at most 1 and
whose throw is nonzero whenever a ball lands is valid
(valid_from_states). If the throws at s and at a later t land at the
same time, the ball thrown at s is in the state at t, landing with the
throw at t (state_from_earlier, back_of_nat). A zero throw at t then
contradicts the second condition, and a nonzero one puts two balls in
one place of the state at t + 1 (no_collision_at, no_collision_ahead).
This is the converse of state_le_one_from_valid and landing_from_valid
of siteswap.ny. The pattern of a necklace satisfies both conditions
(pattern_of_valid), its sets are those of the necklace
(pattern_of_sets), and so it has k balls (pattern_from_necklace).

The correspondence. From a necklace to its pattern and back gives the
necklace (necklace_pattern_necklace). From a valid bounded pattern to
its necklace and back gives the pattern (pattern_necklace_pattern): when
the throw at t is h + 1, the new element at t is the residue of
t + h + 1: the set at t + 1 holds it, and the set at t with the residue
of t removed does not, by validity (pattern_new). As necklaces form a
set, the fibres of necklace_of are contractible
(necklace_correspondence, by contr_fibre_from_inverse of hlevel.ny).
The same holds with the definition by cases: the map from valid bounded
patterns to necklaces by cases has contractible fibres too
(necklace_cases_of, pattern_from_cases, necklace_cases_correspondence).

No balls, and n balls. The only necklace of type (0, n) has all sets
empty, and the only one of type (n, n) has all sets full (necklace_zero,
necklace_full; false_from_count_zero, true_from_count_full of
subsets.ny). So exactly one valid bounded pattern has no balls, 0…0, and
exactly one has n balls, n…n (bounded_zero, bounded_full,
zero_ball_pattern, full_ball_pattern).

Bounded affine permutations. The correspondence of affine.ny between
valid siteswaps and affine permutations with i ≤ g i restricts to the
bounded ones: the affine permutation of a valid bounded siteswap has
g i ≤ i + n for every i, and a siteswap read off an affine permutation
with i ≤ g i ≤ i + n is bounded (BelowShift, below_of_bounded,
bounded_of_below). So the valid bounded siteswaps correspond to the
affine permutations with i ≤ g i ≤ i + n (BoundedValid, BoundedAffine,
bounded_affine_equiv). The number of balls is the average displacement
(balls_av of affine.ny).

Examples. The necklaces of 330 and 312, with 2 balls and n = 3, are
({0, 1}, {0, 1}, {0, 1}) and ({0, 1}, {0, 1}, {0, 2}), and those of 000
and 333 have all sets empty and all sets full (necklaces_of_patterns).
Going back from these necklaces gives 330, 312, 000 and 333
(patterns_of_necklaces). By enumeration, there are 2, 5 and 16 valid
bounded siteswaps of period 1, 2 and 3 (bounded_counts), and the
necklaces of types (0, 3) to (3, 3) number 1, 7, 7 and 1
(necklace_counts, deciding the condition with necklace_dec). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/zmod"
import "../../lib/perm"
import "../../lib/int"
import "../../lib/int_div"
import "../../lib/subsets"
import "affine"
import "siteswap"

{` Offsets. `}
def offset (m : Nat) (x r : Fin (suc. m)) : Nat
  ≔ fin_val (suc. m) (zmod_add m r (zmod_neg m x))

def offset_le (m : Nat) (x r : Fin (suc. m)) : Le (offset m x r) m
  ≔ fin_val_le m (zmod_add m r (zmod_neg m x))

def offset_iter (m : Nat) (x r : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m (offset m x r) x) r
  ≔ zmod_add_sub m x r

def zmod_iter_as_add (m e : Nat) (x : Fin (suc. m)) (h : Le e m)
  : Id (Fin (suc. m)) (zmod_iter m e x) (zmod_add m x (zmod_of_nat m e))
  ≔ ap (k ↦ zmod_iter m k x)
      (inv Nat (fin_val (suc. m) (zmod_of_nat m e)) e
         (zmod_of_nat_val m e h))

def offset_of_iter (m : Nat) (x : Fin (suc. m)) (e : Nat) (h : Le e m)
  : Id Nat (offset m x (zmod_iter m e x)) e
  ≔ calc
  offset m x (zmod_iter m e x)
  = fin_val (suc. m)
      (zmod_add m (zmod_add m (zmod_of_nat m e) x) (zmod_neg m x))
      by ap (y ↦ fin_val (suc. m) (zmod_add m y (zmod_neg m x)))
           (cat (Fin (suc. m)) (zmod_iter m e x)
              (zmod_add m x (zmod_of_nat m e))
              (zmod_add m (zmod_of_nat m e) x) (zmod_iter_as_add m e x h)
              (zmod_add_comm m x (zmod_of_nat m e)))
  = fin_val (suc. m) (zmod_of_nat m e)
      by ap (fin_val (suc. m)) (zmod_add_sub_cancel m (zmod_of_nat m e) x)
  = e
      by zmod_of_nat_val m e h ∎

def offset_self (m : Nat) (x : Fin (suc. m)) : Id Nat (offset m x x) zero.
  ≔ ap (fin_val (suc. m)) (zmod_add_neg m x)

def zmod_iter_succ_last (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m m (zmod_succ m x)) x
  ≔ cat (Fin (suc. m)) (zmod_iter m m (zmod_succ m x))
      (zmod_iter m (suc. m) x) x (zmod_iter_succ m m x)
      (zmod_iter_order m x)

def offset_back (m : Nat) (t : Fin (suc. m))
  : Id Nat (offset m (zmod_succ m t) t) m
  ≔ cat Nat (offset m (zmod_succ m t) t)
      (offset m (zmod_succ m t) (zmod_iter m m (zmod_succ m t))) m
      (ap (offset m (zmod_succ m t))
         (inv (Fin (suc. m)) (zmod_iter m m (zmod_succ m t)) t
            (zmod_iter_succ_last m t)))
      (offset_of_iter m (zmod_succ m t) m (le_refl m))

def iter_ne_self (m e : Nat) (x : Fin (suc. m)) (h : Le (suc. e) m)
  (p : Id (Fin (suc. m)) (zmod_iter m (suc. e) x) x)
  : Empty
  ≔ no_zero_eq_suc e
      (calc
         (zero. : Nat)
         = offset m x x
             by inv Nat (offset m x x) zero. (offset_self m x)
         = offset m x (zmod_iter m (suc. e) x)
             by ap (offset m x)
                  (inv (Fin (suc. m)) (zmod_iter m (suc. e) x) x p)
         = suc. e
             by offset_of_iter m x (suc. e) h ∎)

def offset_succ_at (m : Nat) (x r : Fin (suc. m))
  (q : Not (Id (Fin (suc. m)) r x)) (e : Nat) (p : Id Nat (offset m x r) e)
  : Id Nat (offset m x r) (suc. (offset m (zmod_succ m x) r))
  ≔ match e [
| zero. ↦
  match
    q
      (cat (Fin (suc. m)) r (zmod_iter m (offset m x r) x) x
         (inv (Fin (suc. m)) (zmod_iter m (offset m x r) x) r
            (offset_iter m x r)) (ap (k ↦ zmod_iter m k x) p)) [ ]
| suc. e ↦
    let r_eq : Id (Fin (suc. m)) r (zmod_iter m e (zmod_succ m x))
      ≔ cat (Fin (suc. m)) r (zmod_iter m (suc. e) x)
          (zmod_iter m e (zmod_succ m x))
          (cat (Fin (suc. m)) r (zmod_iter m (offset m x r) x)
             (zmod_iter m (suc. e) x)
             (inv (Fin (suc. m)) (zmod_iter m (offset m x r) x) r
                (offset_iter m x r)) (ap (k ↦ zmod_iter m k x) p))
          (inv (Fin (suc. m)) (zmod_iter m e (zmod_succ m x))
             (zmod_iter m (suc. e) x) (zmod_iter_succ m e x)) in
    let le_e : Le e m
      ≔ le_trans e (suc. e) m (le_suc e)
          (le_from_id (offset m x r) (suc. e) m p (offset_le m x r)) in
    cat Nat (offset m x r) (suc. e) (suc. (offset m (zmod_succ m x) r)) p
      (ap (c ↦ suc. c)
         (inv Nat (offset m (zmod_succ m x) r) e
            (cat Nat (offset m (zmod_succ m x) r)
               (offset m (zmod_succ m x) (zmod_iter m e (zmod_succ m x))) e
               (ap (offset m (zmod_succ m x)) r_eq)
               (offset_of_iter m (zmod_succ m x) e le_e))))]

def offset_succ (m : Nat) (x r : Fin (suc. m))
  (q : Not (Id (Fin (suc. m)) r x))
  : Id Nat (offset m x r) (suc. (offset m (zmod_succ m x) r))
  ≔ offset_succ_at m x r q (offset m x r) (refl (offset m x r))

{` Bounded patterns. `}
def Bounded (m : Nat) (a : Siteswap m) : Type
  ≔ (r : Fin (suc. m)) → Le (a r) (suc. m)

def bounded_state (m : Nat) (a : Siteswap m) (b : Bounded m a) (t e : Nat)
  (h : Le (suc. m) e)
  : Id Nat (state m a t e) zero.
  ≔ nat_sum_zero_from (window m a)
      (d ↦ nat_delta (history m a t d) (suc. (nat_add e d)))
      (d ↦
       nat_delta_from_lt (history m a t d) (suc. (nat_add e d))
         (le_trans (history m a t d) (suc. m) (nat_add e d)
            (b (back m (zmod_of_nat m t) d))
            (le_trans (suc. m) e (nat_add e d) h
               (le_add_right e e d (le_refl e)))))

def nat_sum_bounded (H W : Nat) (g : Nat → Nat)
  (zh : (e : Nat) → Le H e → Id Nat (g e) zero.)
  (zw : (e : Nat) → Le W e → Id Nat (g e) zero.)
  : Id Nat (nat_sum H g) (nat_sum W g)
  ≔ match le_dec H W [
| inl. hw ↦
    inv Nat (nat_sum W g) (nat_sum H g) (nat_sum_eq_from_zero H W g hw zh)
| inr. n ↦
    nat_sum_eq_from_zero W H g
      (le_trans W (suc. W) H (le_suc W) (lt_from_not_le H W n)) zw]

def bounded_is_prop (m : Nat) (a : Siteswap m) : IsProp (Bounded m a)
  ≔ pi_is_prop (Fin (suc. m)) (r ↦ Le (a r) (suc. m))
      (r ↦ le_is_prop (a r) (suc. m))

{` Sets read off counts. `}
def nat_pos (x : Nat) : Bool ≔ match x [ zero. ↦ false. | suc. _ ↦ true. ]

def nat_pos_true (x : Nat) (h : Le 1 x) : Id Bool (nat_pos x) true.
  ≔ match x [ zero. ↦ match h [ ] | suc. _ ↦ refl true. ]

def pos_from_nat_pos (x : Nat) (h : Id Bool (nat_pos x) true.) : Le 1 x
  ≔ match x [ zero. ↦ match no_false_eq_true h [ ] | suc. _ ↦ () ]

def bool_nat_pos (x : Nat) (h : Le x 1) : Id Nat (bool_nat (nat_pos x)) x
  ≔ match x [
| zero. ↦ refl zero.
| suc. x ↦ match x [ zero. ↦ refl (1 : Nat) | suc. _ ↦ match h [ ] ]]

def nat_pos_bool_nat (b : Bool) : Id Bool (nat_pos (bool_nat b)) b
  ≔ match b [ false. ↦ refl false. | true. ↦ refl true. ]

def nat_pos_sign (x : Nat) : Id Bool (nat_pos (nat_sign x)) (nat_pos x)
  ≔ match x [ zero. ↦ refl false. | suc. _ ↦ refl true. ]

def nat_pos_false (x : Nat) (h : Le x zero.) : Id Bool (nat_pos x) false.
  ≔ match x [ zero. ↦ refl false. | suc. _ ↦ match h [ ] ]

def bool_nat_le_one (b : Bool) : Le (bool_nat b) 1 ≔ match b [
| false. ↦ ()
| true. ↦ ()]

def true_from_bool_nat (b : Bool) (h : Le 1 (bool_nat b)) : Id Bool b true.
  ≔ match b [ false. ↦ match h [ ] | true. ↦ refl true. ]

def le_of_id (x y : Nat) (p : Id Nat x y) : Le x y
  ≔ le_from_id_upper x x y p (le_refl x)

{` The sets of a pattern. `}
def pattern_set (m : Nat) (a : Siteswap m) (t : Nat) (r : Fin (suc. m))
  : Bool
  ≔ nat_pos (state m a t (offset m (zmod_of_nat m t) r))

def pattern_set_from_zmod (m : Nat) (a : Siteswap m) (s t : Nat)
  (p : Id (Fin (suc. m)) (zmod_of_nat m s) (zmod_of_nat m t))
  : Id (Fin (suc. m) → Bool) (pattern_set m a s) (pattern_set m a t)
  ≔ funext (Fin (suc. m)) Bool (pattern_set m a s) (pattern_set m a t)
      (r ↦
       cat Bool (pattern_set m a s r)
         (nat_pos (state m a t (offset m (zmod_of_nat m s) r)))
         (pattern_set m a t r)
         (ap nat_pos
            (state_id_from_zmod m a s t p (offset m (zmod_of_nat m s) r)))
         (ap (y ↦ nat_pos (state m a t (offset m y r))) p))

def pattern_step (m : Nat) (a : Siteswap m) (t : Nat)
  : Sub (suc. m)
      (set_remove (suc. m) (zmod_of_nat m t) (pattern_set m a t))
      (pattern_set m a (suc. t))
  ≔ r h ↦
  let x ≔ zmod_of_nat m t in
  let rm ≔ set_remove_true (suc. m) x (pattern_set m a t) r h in
  let e ≔ offset m (zmod_succ m x) r in
  nat_pos_true (state m a (suc. t) e)
    (le_from_id_upper 1
       (nat_add (state m a t (suc. e)) (nat_delta (throw m a t) (suc. e)))
       (state m a (suc. t) e)
       (inv Nat (state m a (suc. t) e)
          (nat_add (state m a t (suc. e))
             (nat_delta (throw m a t) (suc. e))) (state_succ m a t e))
       (le_add_right 1 (state m a t (suc. e))
          (nat_delta (throw m a t) (suc. e))
          (le_from_id_upper 1 (state m a t (offset m x r))
             (state m a t (suc. e))
             (ap (state m a t) (offset_succ m x r (rm .fst)))
             (pos_from_nat_pos (state m a t (offset m x r)) (rm .snd)))))

def offset_bijective (m : Nat) (x : Fin (suc. m))
  : Bijective (Fin (suc. m)) (Fin (suc. m))
      (r ↦ zmod_add m r (zmod_neg m x))
  ≔ bijective_from_inverse (Fin (suc. m)) (Fin (suc. m))
      (r ↦ zmod_add m r (zmod_neg m x)) (y ↦ zmod_add m y x)
      (r ↦
       cat (Fin (suc. m)) (zmod_add m (zmod_add m r (zmod_neg m x)) x)
         (zmod_add m x (zmod_add m r (zmod_neg m x))) r
         (zmod_add_comm m (zmod_add m r (zmod_neg m x)) x)
         (zmod_add_sub m x r)) (y ↦ zmod_add_sub_cancel m y x)

def pattern_set_count (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : Bounded m a) (t : Nat)
  : Id Nat (fin_count (suc. m) (pattern_set m a t)) (balls m a t)
  ≔
  let x ≔ zmod_of_nat m t in
  calc
    fin_count (suc. m) (pattern_set m a t)
    = fin_sum (suc. m) (r ↦ state m a t (offset m x r))
        by fin_sum_ext (suc. m) (r ↦ bool_nat (pattern_set m a t r))
             (r ↦ state m a t (offset m x r))
             (r ↦
              bool_nat_pos (state m a t (offset m x r))
                (state_le_one_from_valid m a v t (offset m x r)))
    = nat_sum (suc. m) (state m a t)
        by fin_sum_bij (suc. m) (r ↦ zmod_add m r (zmod_neg m x))
             (offset_bijective m x) (y ↦ state m a t (fin_val (suc. m) y))
    = balls m a t
        by nat_sum_bounded (suc. m) (window m a) (state m a t)
             (bounded_state m a b t) (state_beyond m a t) ∎

{` Grassmann necklaces. `}
def NecklaceOn (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool) : Type
  ≔ Prod ((t : Fin (suc. m)) → Id Nat (fin_count (suc. m) (I t)) k)
      ((t : Fin (suc. m))
       → Sub (suc. m) (set_remove (suc. m) t (I t)) (I (zmod_succ m t)))

def Necklace (m k : Nat) : Type
  ≔ Pair (Fin (suc. m) → Fin (suc. m) → Bool) (NecklaceOn m k)

def necklace_on_is_prop (m k : Nat)
  (I : Fin (suc. m) → Fin (suc. m) → Bool)
  : IsProp (NecklaceOn m k I)
  ≔ prod_is_prop ((t : Fin (suc. m)) → Id Nat (fin_count (suc. m) (I t)) k)
      ((t : Fin (suc. m))
       → Sub (suc. m) (set_remove (suc. m) t (I t)) (I (zmod_succ m t)))
      (pi_is_prop (Fin (suc. m)) (t ↦ Id Nat (fin_count (suc. m) (I t)) k)
         (t ↦ nat_is_set (fin_count (suc. m) (I t)) k))
      (pi_is_prop (Fin (suc. m))
         (t ↦
          Sub (suc. m) (set_remove (suc. m) t (I t)) (I (zmod_succ m t)))
         (t ↦
          sub_is_prop (suc. m) (set_remove (suc. m) t (I t))
            (I (zmod_succ m t))))

def necklace_is_set (m k : Nat) : IsSet (Necklace m k)
  ≔ pair_is_set (Fin (suc. m) → Fin (suc. m) → Bool)
      (fun_is_set (Fin (suc. m)) (Fin (suc. m) → Bool)
         (fun_is_set (Fin (suc. m)) Bool bool_is_set)) (NecklaceOn m k)
      (necklace_on_is_prop m k)

{` From patterns to necklaces. `}
def BoundedPattern (m k : Nat) : Type
  ≔ Pair (Siteswap m)
      (a ↦
       Prod (Prod (Valid m a) (Bounded m a)) (Id Nat (balls m a zero.) k))

def necklace_sets (m : Nat) (a : Siteswap m) (x : Fin (suc. m))
  : Fin (suc. m) → Bool
  ≔ pattern_set m a (fin_val (suc. m) x)

def necklace_sets_of_nat (m : Nat) (a : Siteswap m) (t : Nat)
  : Id (Fin (suc. m) → Bool) (necklace_sets m a (zmod_of_nat m t))
      (pattern_set m a t)
  ≔ pattern_set_from_zmod m a (fin_val (suc. m) (zmod_of_nat m t)) t
      (zmod_section m (zmod_of_nat m t))

def necklace_sets_step (m : Nat) (a : Siteswap m) (x : Fin (suc. m))
  : Sub (suc. m) (set_remove (suc. m) x (necklace_sets m a x))
      (necklace_sets m a (zmod_succ m x))
  ≔ r h ↦
  let t ≔ fin_val (suc. m) x in
  tr (Fin (suc. m) → Bool) (B ↦ Id Bool (B r) true.)
    (pattern_set m a (suc. t)) (necklace_sets m a (zmod_succ m x))
    (pattern_set_from_zmod m a (suc. t) (fin_val (suc. m) (zmod_succ m x))
       (cat (Fin (suc. m)) (zmod_succ m (zmod_of_nat m t)) (zmod_succ m x)
          (zmod_of_nat m (fin_val (suc. m) (zmod_succ m x)))
          (ap (zmod_succ m) (zmod_section m x))
          (inv (Fin (suc. m))
             (zmod_of_nat m (fin_val (suc. m) (zmod_succ m x)))
             (zmod_succ m x) (zmod_section m (zmod_succ m x)))))
    (pattern_step m a t r
       (tr (Fin (suc. m))
          (y ↦ Id Bool (set_remove (suc. m) y (pattern_set m a t) r) true.)
          x (zmod_of_nat m t)
          (inv (Fin (suc. m)) (zmod_of_nat m t) x (zmod_section m x)) h))

def necklace_of (m k : Nat) (p : BoundedPattern m k) : Necklace m k ≔ (
  necklace_sets m (p .fst),
  (x ↦
     cat Nat (fin_count (suc. m) (necklace_sets m (p .fst) x))
       (balls m (p .fst) (fin_val (suc. m) x)) k
       (pattern_set_count m (p .fst) (p .snd .fst .fst) (p .snd .fst .snd)
          (fin_val (suc. m) x))
       (cat Nat (balls m (p .fst) (fin_val (suc. m) x))
          (balls m (p .fst) zero.) k
          (balls_from_valid m (p .fst) (p .snd .fst .fst)
             (fin_val (suc. m) x)) (p .snd .snd)),
   x ↦ necklace_sets_step m (p .fst) x))

{` What a necklace does at one step. `}
def necklace_stays (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) false.)
  : Sub (suc. m) (I (zmod_succ m t)) (I t)
  ≔ sub_from_count (suc. m) (I t) (I (zmod_succ m t))
      (r q ↦ c .snd t r (sub_remove (suc. m) (I t) (I t) (s a ↦ a) t p r q))
      (le_of_id (fin_count (suc. m) (I (zmod_succ m t)))
         (fin_count (suc. m) (I t))
         (cat Nat (fin_count (suc. m) (I (zmod_succ m t))) k
            (fin_count (suc. m) (I t)) (c .fst (zmod_succ m t))
            (inv Nat (fin_count (suc. m) (I t)) k (c .fst t))))

def New (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t r : Fin (suc. m))
  : Type
  ≔ Prod (Id Bool (I (zmod_succ m t) r) true.)
      (Id Bool (set_remove (suc. m) t (I t) r) false.)

def necklace_new (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  : Pair (Fin (suc. m)) (New m I t)
  ≔ fin_count_gap (suc. m) (set_remove (suc. m) t (I t))
      (I (zmod_succ m t))
      (le_of_id (suc. (fin_count (suc. m) (set_remove (suc. m) t (I t))))
         (fin_count (suc. m) (I (zmod_succ m t)))
         (calc
            (suc. (fin_count (suc. m) (set_remove (suc. m) t (I t))) : Nat)
            = fin_count (suc. m) (I t)
                by ← fin_count_remove (suc. m) (I t) t p
            = k
                by c .fst t
            = fin_count (suc. m) (I (zmod_succ m t))
                by ← c .fst (zmod_succ m t) ∎))

def necklace_back (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (j : Fin (suc. m)) (nj : New m I t j)
  : Sub (suc. m) (I (zmod_succ m t))
      (set_insert (suc. m) j (set_remove (suc. m) t (I t)))
  ≔
  let A ≔ set_remove (suc. m) t (I t) in
  let B ≔ I (zmod_succ m t) in
  sub_from_count (suc. m) (set_insert (suc. m) j A) B
    (sub_insert (suc. m) A B (c .snd t) j (nj .fst))
    (le_of_id (fin_count (suc. m) B)
       (fin_count (suc. m) (set_insert (suc. m) j A))
       (calc
          fin_count (suc. m) B
          = k
              by c .fst (zmod_succ m t)
          = fin_count (suc. m) (I t)
              by ← c .fst t
          = suc. (fin_count (suc. m) A)
              by fin_count_remove (suc. m) (I t) t p
          = fin_count (suc. m) (set_insert (suc. m) j A)
              by ← fin_count_insert (suc. m) A j (nj .snd) ∎))

def necklace_new_unique (m k : Nat)
  (I : Fin (suc. m) → Fin (suc. m) → Bool) (c : NecklaceOn m k I)
  (t : Fin (suc. m)) (p : Id Bool (I t t) true.) (j r : Fin (suc. m))
  (nj : New m I t j) (nr : New m I t r)
  : Id (Fin (suc. m)) r j
  ≔ set_insert_true (suc. m) j r (set_remove (suc. m) t (I t))
      (necklace_back m k I c t p j nj r (nr .fst)) (nr .snd)

def new_in (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t j : Fin (suc. m)) (nj : New m I t j) (b : Bool)
  (p : Id Bool (I t t) b)
  : Id Bool (I t t) true.
  ≔ match b [
| true. ↦ p
| false. ↦
    tr (Fin (suc. m)) (y ↦ Id Bool (I t y) true.) j t
      (remove_false_true (suc. m) t (I t) j (nj .snd)
         (necklace_stays m k I c t p j (nj .fst)))
      (necklace_stays m k I c t p j (nj .fst))]

{` The definition by cases. `}
def CasesAt (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m))
  : Type
  ≔ Prod
      (Id Bool (I t t) false.
       → Id (Fin (suc. m) → Bool) (I (zmod_succ m t)) (I t))
      (Id Bool (I t t) true.
       → Pair (Fin (suc. m))
           (j ↦
            Id (Fin (suc. m) → Bool) (I (zmod_succ m t))
              (set_insert (suc. m) j (set_remove (suc. m) t (I t)))))

def CasesOn (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool) : Type
  ≔ Prod ((t : Fin (suc. m)) → Id Nat (fin_count (suc. m) (I t)) k)
      ((t : Fin (suc. m)) → CasesAt m I t)

def NecklaceByCases (m k : Nat) : Type
  ≔ Pair (Fin (suc. m) → Fin (suc. m) → Bool) (CasesOn m k)

def necklace_cases (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I)
  : CasesOn m k I
  ≔ (
  c .fst,
  t ↦ (
    p ↦
      set_ext (suc. m) (I (zmod_succ m t)) (I t)
        (necklace_stays m k I c t p)
        (r q ↦
         c .snd t r (sub_remove (suc. m) (I t) (I t) (s a ↦ a) t p r q)),
    p ↦
      let jn ≔ necklace_new m k I c t p in
      (jn .fst,
       set_ext (suc. m) (I (zmod_succ m t))
         (set_insert (suc. m) (jn .fst) (set_remove (suc. m) t (I t)))
         (necklace_back m k I c t p (jn .fst) (jn .snd))
         (sub_insert (suc. m) (set_remove (suc. m) t (I t))
            (I (zmod_succ m t)) (c .snd t) (jn .fst) (jn .snd .fst)))))

def cases_step (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t r : Fin (suc. m)) (ct : CasesAt m I t)
  (h : Id Bool (set_remove (suc. m) t (I t) r) true.) (b : Bool)
  (p : Id Bool (I t t) b)
  : Id Bool (I (zmod_succ m t) r) true.
  ≔ match b [
| false. ↦
    cat Bool (I (zmod_succ m t) r) (I t r) true.
      (happly (Fin (suc. m)) Bool (I (zmod_succ m t)) (I t) (ct .fst p) r)
      (set_remove_true (suc. m) t (I t) r h .snd)
| true. ↦
    cat Bool (I (zmod_succ m t) r)
      (set_insert (suc. m) (ct .snd p .fst) (set_remove (suc. m) t (I t)) r)
      true.
      (happly (Fin (suc. m)) Bool (I (zmod_succ m t))
         (set_insert (suc. m) (ct .snd p .fst)
            (set_remove (suc. m) t (I t))) (ct .snd p .snd) r)
      (insert_keeps (suc. m) (ct .snd p .fst) (set_remove (suc. m) t (I t))
         r h)]

def necklace_from_cases (m k : Nat)
  (I : Fin (suc. m) → Fin (suc. m) → Bool) (c : CasesOn m k I)
  : NecklaceOn m k I
  ≔ (
  c .fst,
  t r h ↦ cases_step m I t r (c .snd t) h (I t t) (refl (I t t)))

def new_from_insert (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (j : Fin (suc. m))
  (e : Id (Fin (suc. m) → Bool) (I (zmod_succ m t))
         (set_insert (suc. m) j (set_remove (suc. m) t (I t))))
  : New m I t j
  ≔
  let A ≔ set_remove (suc. m) t (I t) in
  (cat Bool (I (zmod_succ m t) j) (set_insert (suc. m) j A j) true.
     (happly (Fin (suc. m)) Bool (I (zmod_succ m t))
        (set_insert (suc. m) j A) e j) (set_insert_self (suc. m) j A),
   bool_false_from_not_true (A j)
     (aj ↦
      no_suc_le_self (fin_count (suc. m) A)
        (le_of_id (suc. (fin_count (suc. m) A)) (fin_count (suc. m) A)
           (calc
              (suc. (fin_count (suc. m) A) : Nat)
              = fin_count (suc. m) (I t)
                  by ← fin_count_remove (suc. m) (I t) t p
              = k
                  by c .fst t
              = fin_count (suc. m) (I (zmod_succ m t))
                  by ← c .fst (zmod_succ m t)
              = fin_count (suc. m) (set_insert (suc. m) j A)
                  by ap (fin_count (suc. m)) e
              = fin_count (suc. m) A
                  by ap (fin_count (suc. m))
                       (insert_absorb (suc. m) j A aj) ∎))))

def cases_at_is_prop (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m))
  : IsProp (CasesAt m I t)
  ≔ prod_is_prop
      (Id Bool (I t t) false.
       → Id (Fin (suc. m) → Bool) (I (zmod_succ m t)) (I t))
      (Id Bool (I t t) true.
       → Pair (Fin (suc. m))
           (j ↦
            Id (Fin (suc. m) → Bool) (I (zmod_succ m t))
              (set_insert (suc. m) j (set_remove (suc. m) t (I t)))))
      (pi_is_prop (Id Bool (I t t) false.)
         (_ ↦ Id (Fin (suc. m) → Bool) (I (zmod_succ m t)) (I t))
         (_ ↦
          fun_is_set (Fin (suc. m)) Bool bool_is_set (I (zmod_succ m t))
            (I t)))
      (pi_is_prop (Id Bool (I t t) true.)
         (_ ↦
          Pair (Fin (suc. m))
            (j ↦
             Id (Fin (suc. m) → Bool) (I (zmod_succ m t))
               (set_insert (suc. m) j (set_remove (suc. m) t (I t)))))
         (p w w' ↦
          pair_id_from_fst (Fin (suc. m))
            (j ↦
             Id (Fin (suc. m) → Bool) (I (zmod_succ m t))
               (set_insert (suc. m) j (set_remove (suc. m) t (I t))))
            (j ↦
             fun_is_set (Fin (suc. m)) Bool bool_is_set (I (zmod_succ m t))
               (set_insert (suc. m) j (set_remove (suc. m) t (I t)))) w w'
            (necklace_new_unique m k I c t p (w' .fst) (w .fst)
               (new_from_insert m k I c t p (w' .fst) (w' .snd))
               (new_from_insert m k I c t p (w .fst) (w .snd)))))

def cases_on_is_prop (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  : IsProp (CasesOn m k I)
  ≔ x y ↦
    prod_is_prop ((t : Fin (suc. m)) → Id Nat (fin_count (suc. m) (I t)) k)
      ((t : Fin (suc. m)) → CasesAt m I t)
      (pi_is_prop (Fin (suc. m)) (t ↦ Id Nat (fin_count (suc. m) (I t)) k)
         (t ↦ nat_is_set (fin_count (suc. m) (I t)) k))
      (pi_is_prop (Fin (suc. m)) (t ↦ CasesAt m I t)
         (t ↦ cases_at_is_prop m k I (necklace_from_cases m k I x) t)) x y

def necklace_by_cases (m k : Nat) (N : Necklace m k) : NecklaceByCases m k
  ≔ (N .fst, necklace_cases m k (N .fst) (N .snd))

def necklace_of_cases (m k : Nat) (N : NecklaceByCases m k) : Necklace m k
  ≔ (N .fst, necklace_from_cases m k (N .fst) (N .snd))

def necklace_cases_is_set (m k : Nat) : IsSet (NecklaceByCases m k)
  ≔ pair_is_set (Fin (suc. m) → Fin (suc. m) → Bool)
      (fun_is_set (Fin (suc. m)) (Fin (suc. m) → Bool)
         (fun_is_set (Fin (suc. m)) Bool bool_is_set)) (CasesOn m k)
      (cases_on_is_prop m k)

def necklace_cases_necklace (m k : Nat) (N : Necklace m k)
  : Id (Necklace m k) (necklace_of_cases m k (necklace_by_cases m k N)) N
  ≔ pair_id_from_fst (Fin (suc. m) → Fin (suc. m) → Bool) (NecklaceOn m k)
      (necklace_on_is_prop m k)
      (necklace_of_cases m k (necklace_by_cases m k N)) N (refl (N .fst))

def cases_necklace_cases (m k : Nat) (N : NecklaceByCases m k)
  : Id (NecklaceByCases m k)
      (necklace_by_cases m k (necklace_of_cases m k N)) N
  ≔ pair_id_from_fst (Fin (suc. m) → Fin (suc. m) → Bool) (CasesOn m k)
      (cases_on_is_prop m k)
      (necklace_by_cases m k (necklace_of_cases m k N)) N (refl (N .fst))

def necklace_cases_equiv (m k : Nat) (N : NecklaceByCases m k)
  : Contr
      (Fibre (Necklace m k) (NecklaceByCases m k) (necklace_by_cases m k) N)
  ≔ contr_fibre_from_inverse (Necklace m k) (NecklaceByCases m k)
      (necklace_cases_is_set m k) (necklace_by_cases m k)
      (necklace_of_cases m k) (necklace_cases_necklace m k)
      (cases_necklace_cases m k) N

{` From necklaces to patterns. `}
def is_new (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t r : Fin (suc. m))
  : Bool
  ≔ band (I (zmod_succ m t) r) (bnot (set_remove (suc. m) t (I t) r))

def new_from_is_new (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t r : Fin (suc. m)) (h : Id Bool (is_new m I t r) true.)
  : New m I t r
  ≔ (
  band_fst (I (zmod_succ m t) r) (bnot (set_remove (suc. m) t (I t) r)) h,
  bnot_true (set_remove (suc. m) t (I t) r)
    (band_snd (I (zmod_succ m t) r) (bnot (set_remove (suc. m) t (I t) r))
       h))

def is_new_from_new (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t r : Fin (suc. m)) (n : New m I t r)
  : Id Bool (is_new m I t r) true.
  ≔ cat Bool (is_new m I t r) (bnot (set_remove (suc. m) t (I t) r)) true.
      (ap (y ↦ band y (bnot (set_remove (suc. m) t (I t) r))) (n .fst))
      (ap bnot (n .snd))

def NewSearch (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m))
  : Type
  ≔ Sum
      (Pair (Fin (suc. m))
         (FinLeast (suc. m) (r ↦ Id Bool (is_new m I t r) true.)))
      ((r : Fin (suc. m)) → Not (Id Bool (is_new m I t r) true.))

def new_search (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m))
  : NewSearch m I t
  ≔ fin_least (suc. m) (r ↦ Id Bool (is_new m I t r) true.)
      (r ↦ bool_true_dec (is_new m I t r))

def new_throw (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m)) (w : NewSearch m I t)
  : Nat
  ≔ match w [
| inl. u ↦ suc. (offset m (zmod_succ m t) (u .fst))
| inr. _ ↦ zero.]

def throw_at (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m)) (b : Bool)
  : Nat
  ≔ match b [ false. ↦ zero. | true. ↦ new_throw m I t (new_search m I t) ]

def pattern_of (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  : Siteswap m
  ≔ t ↦ throw_at m I t (I t t)

def pattern_of_out (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m)) (p : Id Bool (I t t) false.)
  : Id Nat (pattern_of m I t) zero.
  ≔ ap (throw_at m I t) p

def new_throw_value (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (j : Fin (suc. m)) (nj : New m I t j) (w : NewSearch m I t)
  : Id Nat (new_throw m I t w) (suc. (offset m (zmod_succ m t) j))
  ≔ match w [
| inl. u ↦
    ap (y ↦ suc. (offset m (zmod_succ m t) y))
      (necklace_new_unique m k I c t p j (u .fst) nj
         (new_from_is_new m I t (u .fst) (u .snd .fst)))
| inr. no ↦ match no j (is_new_from_new m I t j nj) [ ]]

def pattern_of_in (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (j : Fin (suc. m)) (nj : New m I t j)
  : Id Nat (pattern_of m I t) (suc. (offset m (zmod_succ m t) j))
  ≔ cat Nat (pattern_of m I t) (throw_at m I t true.)
      (suc. (offset m (zmod_succ m t) j)) (ap (throw_at m I t) p)
      (new_throw_value m k I c t p j nj (new_search m I t))

def pattern_of_return (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (q : Id Bool (I (zmod_succ m t) t) true.)
  : Id Nat (pattern_of m I t) (suc. m)
  ≔ cat Nat (pattern_of m I t) (suc. (offset m (zmod_succ m t) t)) (suc. m)
      (pattern_of_in m k I c t p t (q, set_remove_self (suc. m) t (I t)))
      (ap (z ↦ suc. z) (offset_back m t))

def pattern_of_moved (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (j : Fin (suc. m)) (nj : New m I t j) (q : Not (Id (Fin (suc. m)) j t))
  : Id Nat (pattern_of m I t) (offset m t j)
  ≔ cat Nat (pattern_of m I t) (suc. (offset m (zmod_succ m t) j))
      (offset m t j) (pattern_of_in m k I c t p j nj)
      (inv Nat (offset m t j) (suc. (offset m (zmod_succ m t) j))
         (offset_succ m t j q))

def new_throw_le (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m)) (w : NewSearch m I t)
  : Le (new_throw m I t w) (suc. m)
  ≔ match w [ inl. u ↦ offset_le m (zmod_succ m t) (u .fst) | inr. _ ↦ () ]

def throw_at_le (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t : Fin (suc. m)) (b : Bool)
  : Le (throw_at m I t b) (suc. m)
  ≔ match b [ false. ↦ () | true. ↦ new_throw_le m I t (new_search m I t) ]

def pattern_of_bounded (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  : Bounded m (pattern_of m I)
  ≔ t ↦ throw_at_le m I t (I t t)

{` One step of a necklace, counted. `}
def transition_bool (A B : Bool) (h : Id Bool A true. → Id Bool B true.)
  : Id Nat (bool_nat B) (nat_add (bool_nat A) (bool_nat (band B (bnot A))))
  ≔ match A, B [
| true., true. ↦ refl (1 : Nat)
| true., false. ↦ match no_false_eq_true (h (refl true.)) [ ]
| false., true. ↦ refl (1 : Nat)
| false., false. ↦ refl (zero. : Nat)]

def necklace_transition (m k : Nat)
  (I : Fin (suc. m) → Fin (suc. m) → Bool) (c : NecklaceOn m k I)
  (x r : Fin (suc. m))
  : Id Nat (bool_nat (I (zmod_succ m x) r))
      (nat_add (bool_nat (set_remove (suc. m) x (I x) r))
         (bool_nat (is_new m I x r)))
  ≔ transition_bool (set_remove (suc. m) x (I x) r) (I (zmod_succ m x) r)
      (c .snd x r)

def is_new_false (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) false.)
  (r : Fin (suc. m))
  : Id Bool (is_new m I t r) false.
  ≔ bool_false_from_not_true (is_new m I t r)
      (h ↦
       no_true_eq_false
         (cat Bool true. (I t t) false.
            (inv Bool (I t t) true.
               (new_in m k I c t r (new_from_is_new m I t r h) (I t t)
                  (refl (I t t)))) p))

def throw_delta_new (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (p : Id Bool (I t t) true.)
  (j : Fin (suc. m)) (nj : New m I t j) (e : Nat) (h : Le e m) (b : Bool)
  (q : Id Bool (is_new m I t (zmod_iter m e (zmod_succ m t))) b)
  : Id Nat (nat_delta (offset m (zmod_succ m t) j) e) (bool_nat b)
  ≔ match b [
| true. ↦ calc
    nat_delta (offset m (zmod_succ m t) j) e
    = nat_delta (offset m (zmod_succ m t) (zmod_iter m e (zmod_succ m t)))
        e
        by ap (y ↦ nat_delta (offset m (zmod_succ m t) y) e)
             (inv (Fin (suc. m)) (zmod_iter m e (zmod_succ m t)) j
                (necklace_new_unique m k I c t p j
                   (zmod_iter m e (zmod_succ m t)) nj
                   (new_from_is_new m I t (zmod_iter m e (zmod_succ m t)) q)))
    = nat_delta e e
        by ap (z ↦ nat_delta z e) (offset_of_iter m (zmod_succ m t) e h)
    = 1
        by nat_delta_self e ∎
| false. ↦
    nat_delta_from_neq (offset m (zmod_succ m t) j) e
      (o ↦
       no_true_eq_false
         (cat Bool true. (is_new m I t (zmod_iter m e (zmod_succ m t)))
            false.
            (cat Bool true. (is_new m I t j)
               (is_new m I t (zmod_iter m e (zmod_succ m t)))
               (inv Bool (is_new m I t j) true.
                  (is_new_from_new m I t j nj))
               (ap (is_new m I t)
                  (cat (Fin (suc. m)) j
                     (zmod_iter m (offset m (zmod_succ m t) j)
                        (zmod_succ m t)) (zmod_iter m e (zmod_succ m t))
                     (inv (Fin (suc. m))
                        (zmod_iter m (offset m (zmod_succ m t) j)
                           (zmod_succ m t)) j
                        (offset_iter m (zmod_succ m t) j))
                     (ap (z ↦ zmod_iter m z (zmod_succ m t)) o)))) q))]

def throw_delta_at (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (e : Nat) (h : Le e m)
  (b : Bool) (p : Id Bool (I t t) b)
  : Id Nat (nat_delta (pattern_of m I t) (suc. e))
      (bool_nat (is_new m I t (zmod_iter m e (zmod_succ m t))))
  ≔ match b [
| false. ↦ calc
    nat_delta (pattern_of m I t) (suc. e)
    = nat_delta zero. (suc. e)
        by ap (z ↦ nat_delta z (suc. e)) (pattern_of_out m I t p)
    = bool_nat (is_new m I t (zmod_iter m e (zmod_succ m t)))
        by ap bool_nat
             (inv Bool (is_new m I t (zmod_iter m e (zmod_succ m t)))
                false.
                (is_new_false m k I c t p (zmod_iter m e (zmod_succ m t)))) ∎
| true. ↦
    let jn ≔ necklace_new m k I c t p in
    calc
      nat_delta (pattern_of m I t) (suc. e)
      = nat_delta (suc. (offset m (zmod_succ m t) (jn .fst))) (suc. e)
          by ap (z ↦ nat_delta z (suc. e))
               (pattern_of_in m k I c t p (jn .fst) (jn .snd))
      = bool_nat (is_new m I t (zmod_iter m e (zmod_succ m t)))
          by throw_delta_new m k I c t p (jn .fst) (jn .snd) e h
               (is_new m I t (zmod_iter m e (zmod_succ m t)))
               (refl (is_new m I t (zmod_iter m e (zmod_succ m t)))) ∎]

def throw_delta (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Fin (suc. m)) (e : Nat) (h : Le e m)
  : Id Nat (nat_delta (pattern_of m I t) (suc. e))
      (bool_nat (is_new m I t (zmod_iter m e (zmod_succ m t))))
  ≔ throw_delta_at m k I c t e h (I t t) (refl (I t t))

{` The states of a necklace. `}
def neck_state_at (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (x : Fin (suc. m)) (e : Nat) (d : Sum (Le e m) (Not (Le e m)))
  : Nat
  ≔ match d [ inl. _ ↦ bool_nat (I x (zmod_iter m e x)) | inr. _ ↦ zero. ]

def neck_state (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t e : Nat)
  : Nat
  ≔ neck_state_at m I (zmod_of_nat m t) e (le_dec e m)

def neck_state_in_at (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (x : Fin (suc. m)) (e : Nat) (h : Le e m)
  (d : Sum (Le e m) (Not (Le e m)))
  : Id Nat (neck_state_at m I x e d) (bool_nat (I x (zmod_iter m e x)))
  ≔ match d [
| inl. _ ↦ refl (bool_nat (I x (zmod_iter m e x)))
| inr. n ↦ match n h [ ]]

def neck_state_out_at (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (x : Fin (suc. m)) (e : Nat) (h : Not (Le e m))
  (d : Sum (Le e m) (Not (Le e m)))
  : Id Nat (neck_state_at m I x e d) zero.
  ≔ match d [ inl. l ↦ match h l [ ] | inr. _ ↦ refl (zero. : Nat) ]

def neck_state_in (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t e : Nat) (h : Le e m)
  : Id Nat (neck_state m I t e)
      (bool_nat (I (zmod_of_nat m t) (zmod_iter m e (zmod_of_nat m t))))
  ≔ neck_state_in_at m I (zmod_of_nat m t) e h (le_dec e m)

def neck_state_out (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t e : Nat) (h : Le (suc. m) e)
  : Id Nat (neck_state m I t e) zero.
  ≔ neck_state_out_at m I (zmod_of_nat m t) e
      (l ↦ no_suc_le_self m (le_trans (suc. m) e m h l)) (le_dec e m)

def neck_state_le_one_at (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (x : Fin (suc. m)) (e : Nat) (d : Sum (Le e m) (Not (Le e m)))
  : Le (neck_state_at m I x e d) 1
  ≔ match d [
| inl. _ ↦ bool_nat_le_one (I x (zmod_iter m e x))
| inr. _ ↦ ()]

def neck_state_le_one (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (t e : Nat)
  : Le (neck_state m I t e) 1
  ≔ neck_state_le_one_at m I (zmod_of_nat m t) e (le_dec e m)

def neck_state_succ_last (m k : Nat)
  (I : Fin (suc. m) → Fin (suc. m) → Bool) (c : NecklaceOn m k I) (t : Nat)
  : Id Nat (neck_state m I (suc. t) m)
      (nat_add (neck_state m I t (suc. m))
         (nat_delta (throw m (pattern_of m I) t) (suc. m)))
  ≔
  let x ≔ zmod_of_nat m t in
  let r ≔ zmod_iter m m (zmod_succ m x) in
  calc
    neck_state m I (suc. t) m
    = bool_nat (I (zmod_succ m x) r)
        by neck_state_in m I (suc. t) m (le_refl m)
    = nat_add (bool_nat (set_remove (suc. m) x (I x) r))
        (bool_nat (is_new m I x r))
        by necklace_transition m k I c x r
    = nat_add zero. (bool_nat (is_new m I x r))
        by ap (z ↦ nat_add (bool_nat z) (bool_nat (is_new m I x r)))
             (tr (Fin (suc. m))
                (z ↦ Id Bool (set_remove (suc. m) x (I x) z) false.) x r
                (inv (Fin (suc. m)) r x (zmod_iter_succ_last m x))
                (set_remove_self (suc. m) x (I x)))
    = bool_nat (is_new m I x r)
        by nat_add_zero_left (bool_nat (is_new m I x r))
    = nat_delta (pattern_of m I x) (suc. m)
        by ← throw_delta m k I c x m (le_refl m)
    = nat_add zero. (nat_delta (pattern_of m I x) (suc. m))
        by ← nat_add_zero_left (nat_delta (pattern_of m I x) (suc. m))
    = nat_add (neck_state m I t (suc. m))
        (nat_delta (throw m (pattern_of m I) t) (suc. m))
        by ap (z ↦ nat_add z (nat_delta (pattern_of m I x) (suc. m)))
             (inv Nat (neck_state m I t (suc. m)) zero.
                (neck_state_out m I t (suc. m) (le_refl (suc. m)))) ∎

def neck_state_succ (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t e : Nat)
  : Id Nat (neck_state m I (suc. t) e)
      (nat_add (neck_state m I t (suc. e))
         (nat_delta (throw m (pattern_of m I) t) (suc. e)))
  ≔
  let x ≔ zmod_of_nat m t in
  match le_dec e m [
  | inr. n ↦
      let l ≔ lt_from_not_le e m n in
      calc
        neck_state m I (suc. t) e
        = zero.
            by neck_state_out m I (suc. t) e l
        = nat_add zero. (nat_delta (pattern_of m I x) (suc. e))
            by ap (z ↦ nat_add zero. z)
                 (inv Nat (nat_delta (pattern_of m I x) (suc. e)) zero.
                    (nat_delta_from_lt (pattern_of m I x) (suc. e)
                       (le_trans (pattern_of m I x) (suc. m) e
                          (pattern_of_bounded m I x) l)))
        = nat_add (neck_state m I t (suc. e))
            (nat_delta (throw m (pattern_of m I) t) (suc. e))
            by ap (z ↦ nat_add z (nat_delta (pattern_of m I x) (suc. e)))
                 (inv Nat (neck_state m I t (suc. e)) zero.
                    (neck_state_out m I t (suc. e)
                       (le_trans (suc. m) e (suc. e) l (le_suc e)))) ∎
  | inl. h ↦ match le_lt_or_eq e m h [
    | inr. q ↦
        tr Nat
          (z ↦
           Id Nat (neck_state m I (suc. t) z)
             (nat_add (neck_state m I t (suc. z))
                (nat_delta (throw m (pattern_of m I) t) (suc. z)))) m e
          (inv Nat e m q) (neck_state_succ_last m k I c t)
    | inl. l ↦
        let r ≔ zmod_iter m e (zmod_succ m x) in
        let ne : Not (Id (Fin (suc. m)) r x)
          ≔ w ↦
            iter_ne_self m e x l
              (cat (Fin (suc. m)) (zmod_iter m (suc. e) x) r x
                 (inv (Fin (suc. m)) r (zmod_iter m (suc. e) x)
                    (zmod_iter_succ m e x)) w) in
        calc
          neck_state m I (suc. t) e
          = bool_nat (I (zmod_succ m x) r)
              by neck_state_in m I (suc. t) e h
          = nat_add (bool_nat (set_remove (suc. m) x (I x) r))
              (bool_nat (is_new m I x r))
              by necklace_transition m k I c x r
          = nat_add (bool_nat (I x r)) (bool_nat (is_new m I x r))
              by ap (z ↦ nat_add (bool_nat z) (bool_nat (is_new m I x r)))
                   (set_remove_other (suc. m) x r (I x) ne)
          = nat_add (bool_nat (I x (zmod_iter m (suc. e) x)))
              (bool_nat (is_new m I x r))
              by ap
                   (z ↦
                    nat_add (bool_nat (I x z)) (bool_nat (is_new m I x r)))
                   (zmod_iter_succ m e x)
          = nat_add (neck_state m I t (suc. e)) (bool_nat (is_new m I x r))
              by ap (z ↦ nat_add z (bool_nat (is_new m I x r)))
                   (inv Nat (neck_state m I t (suc. e))
                      (bool_nat (I x (zmod_iter m (suc. e) x)))
                      (neck_state_in m I t (suc. e) l))
          = nat_add (neck_state m I t (suc. e))
              (nat_delta (throw m (pattern_of m I) t) (suc. e))
              by ap (z ↦ nat_add (neck_state m I t (suc. e)) z)
                   (inv Nat (nat_delta (pattern_of m I x) (suc. e))
                      (bool_nat (is_new m I x r))
                      (throw_delta m k I c x e h)) ∎]]

{` Two solutions of the step of states agree. `}
def rec_agree (m : Nat) (a : Siteswap m) (X Y : Nat → Nat → Nat)
  (rx : (t e : Nat)
        → Id Nat (X (suc. t) e)
            (nat_add (X t (suc. e)) (nat_delta (throw m a t) (suc. e))))
  (ry : (t e : Nat)
        → Id Nat (Y (suc. t) e)
            (nat_add (Y t (suc. e)) (nat_delta (throw m a t) (suc. e))))
  (d t : Nat)
  (h : (e : Nat) → Id Nat (X t (nat_add e d)) (Y t (nat_add e d)))
  (e : Nat)
  : Id Nat (X (nat_add t d) e) (Y (nat_add t d) e)
  ≔ match d [
| zero. ↦ h e
| suc. d ↦ calc
    X (nat_add t (suc. d)) e
    = X (nat_add (suc. t) d) e
        by ap (s ↦ X s e)
             (inv Nat (nat_add (suc. t) d) (suc. (nat_add t d))
                (nat_add_suc_left t d))
    = Y (nat_add (suc. t) d) e
        by rec_agree m a X Y rx ry d (suc. t)
             (e' ↦
              calc
                X (suc. t) (nat_add e' d)
                = nat_add (X t (suc. (nat_add e' d)))
                    (nat_delta (throw m a t) (suc. (nat_add e' d)))
                    by rx t (nat_add e' d)
                = nat_add (Y t (suc. (nat_add e' d)))
                    (nat_delta (throw m a t) (suc. (nat_add e' d)))
                    by ap
                         (z ↦
                          nat_add z
                            (nat_delta (throw m a t) (suc. (nat_add e' d))))
                         (h e')
                = Y (suc. t) (nat_add e' d)
                    by ← ry t (nat_add e' d) ∎) e
    = Y (nat_add t (suc. d)) e
        by ap (s ↦ Y s e) (nat_add_suc_left t d) ∎]

def pattern_of_state (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t e : Nat)
  : Id Nat (state m (pattern_of m I) t e) (neck_state m I t e)
  ≔
  let a ≔ pattern_of m I in
  calc
    state m a t e
    = state m a (nat_add t (suc. m)) e
        by ← state_id_from_zmod m a (nat_add t (suc. m)) t
               (zmod_of_nat_period m t) e
    = neck_state m I (nat_add t (suc. m)) e
        by rec_agree m a (state m a) (neck_state m I) (state_succ m a)
             (neck_state_succ m k I c) (suc. m) t
             (e' ↦
              cat Nat (state m a t (nat_add e' (suc. m))) zero.
                (neck_state m I t (nat_add e' (suc. m)))
                (bounded_state m a (pattern_of_bounded m I) t
                   (nat_add e' (suc. m)) (le_add_left e' (suc. m)))
                (inv Nat (neck_state m I t (nat_add e' (suc. m))) zero.
                   (neck_state_out m I t (nat_add e' (suc. m))
                      (le_add_left e' (suc. m))))) e
    = neck_state m I t e
        by ap (z ↦ neck_state_at m I z e (le_dec e m))
             (zmod_of_nat_period m t) ∎

{` Validity from the states. `}
def back_of_nat (m s d : Nat)
  : Id (Fin (suc. m)) (back m (zmod_of_nat m (nat_add s (suc. d))) d)
      (zmod_of_nat m s)
  ≔ zmod_iter_injective m (suc. d)
      (back m (zmod_of_nat m (nat_add s (suc. d))) d) (zmod_of_nat m s)
      (cat (Fin (suc. m))
         (zmod_iter m (suc. d)
            (back m (zmod_of_nat m (nat_add s (suc. d))) d))
         (zmod_of_nat m (nat_add s (suc. d)))
         (zmod_iter m (suc. d) (zmod_of_nat m s))
         (zmod_iter_back m (zmod_of_nat m (nat_add s (suc. d))) d)
         (zmod_of_nat_add_iter m s (suc. d)))

def state_from_earlier (m : Nat) (a : Siteswap m) (s d e : Nat)
  (p : Id Nat (throw m a s) (suc. (nat_add e d)))
  : Le 1 (state m a (nat_add s (suc. d)) e)
  ≔
  let t ≔ nat_add s (suc. d) in
  le_from_id (nat_delta (history m a t d) (suc. (nat_add e d))) 1
    (state m a t e)
    (cat Nat (nat_delta (history m a t d) (suc. (nat_add e d)))
       (nat_delta (suc. (nat_add e d)) (suc. (nat_add e d))) 1
       (ap (z ↦ nat_delta z (suc. (nat_add e d)))
          (cat Nat (history m a t d) (throw m a s) (suc. (nat_add e d))
             (ap a (back_of_nat m s d)) p))
       (nat_delta_self (suc. (nat_add e d))))
    (le_nat_sum (window m a)
       (d' ↦ nat_delta (history m a t d') (suc. (nat_add e d'))) d
       (le_trans (suc. d) (throw m a s) (window m a)
          (le_from_id_upper (suc. d) (suc. (nat_add e d)) (throw m a s)
             (inv Nat (throw m a s) (suc. (nat_add e d)) p)
             (le_add_left e d)) (throw_le m a s)))

def no_collision_at (m : Nat) (a : Siteswap m)
  (le1 : (t e : Nat) → Le (state m a t e) 1)
  (land0 : (t : Nat) → Le 1 (state m a t zero.) → Le 1 (throw m a t))
  (t e : Nat) (q : Id Nat (throw m a t) e) (h : Le 1 (state m a t e))
  : Empty
  ≔ match e [
| zero. ↦ match le_from_id_upper 1 (throw m a t) zero. q (land0 t h) [ ]
| suc. e ↦
  match
    le_trans 2 (state m a (suc. t) e) 1
      (le_from_id_upper 2
         (nat_add (state m a t (suc. e)) (nat_delta (throw m a t) (suc. e)))
         (state m a (suc. t) e)
         (inv Nat (state m a (suc. t) e)
            (nat_add (state m a t (suc. e))
               (nat_delta (throw m a t) (suc. e))) (state_succ m a t e))
         (le_from_id_upper 2 (nat_add (state m a t (suc. e)) 1)
            (nat_add (state m a t (suc. e))
               (nat_delta (throw m a t) (suc. e)))
            (ap (z ↦ nat_add (state m a t (suc. e)) z)
               (inv Nat (nat_delta (throw m a t) (suc. e)) 1
                  (cat Nat (nat_delta (throw m a t) (suc. e))
                     (nat_delta (suc. e) (suc. e)) 1
                     (ap (z ↦ nat_delta z (suc. e)) q) (nat_delta_self e))))
            h)) (le1 (suc. t) e) [ ]]

def no_collision_ahead (m : Nat) (a : Siteswap m)
  (le1 : (t e : Nat) → Le (state m a t e) 1)
  (land0 : (t : Nat) → Le 1 (state m a t zero.) → Le 1 (throw m a t))
  (s d : Nat) (p : Id Nat (land m a s) (land m a (nat_add s (suc. d))))
  : Empty
  ≔
  let t ≔ nat_add s (suc. d) in
  let e ≔ throw m a t in
  no_collision_at m a le1 land0 t e (refl e)
    (state_from_earlier m a s d e
       (calc
          throw m a s
          = nat_add (suc. d) e
              by nat_add_cancel_left s (throw m a s) (nat_add (suc. d) e)
                   (cat Nat (land m a s) (land m a t)
                      (nat_add s (nat_add (suc. d) e)) p
                      (nat_add_assoc s (suc. d) e))
          = suc. (nat_add d e)
              by nat_add_suc_left d e
          = suc. (nat_add e d)
              by ap (z ↦ suc. z) (nat_add_comm d e) ∎))

def valid_from_states (m : Nat) (a : Siteswap m)
  (le1 : (t e : Nat) → Le (state m a t e) 1)
  (land0 : (t : Nat) → Le 1 (state m a t zero.) → Le 1 (throw m a t))
  : Valid m a
  ≔ s t p ↦ match le_dec (suc. s) t [
| inl. l ↦
    let w ≔ lt_split s t l in
    match
      no_collision_ahead m a le1 land0 s (w .fst)
        (cat Nat (land m a s) (land m a t)
           (land m a (nat_add s (suc. (w .fst)))) p
           (ap (land m a) (w .snd))) [ ]
| inr. n ↦ match le_lt_or_eq t s (lt_from_not_le (suc. s) t n) [
  | inl. l ↦
      let w ≔ lt_split t s l in
      match
        no_collision_ahead m a le1 land0 t (w .fst)
          (cat Nat (land m a t) (land m a s)
             (land m a (nat_add t (suc. (w .fst))))
             (inv Nat (land m a s) (land m a t) p) (ap (land m a) (w .snd))) [ ]
  | inr. q ↦ inv Nat t s q]]

{` The pattern of a necklace is valid, bounded and has k balls. `}
def pattern_of_valid (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I)
  : Valid m (pattern_of m I)
  ≔ valid_from_states m (pattern_of m I)
      (t e ↦
       le_from_id (neck_state m I t e) (state m (pattern_of m I) t e) 1
         (inv Nat (state m (pattern_of m I) t e) (neck_state m I t e)
            (pattern_of_state m k I c t e)) (neck_state_le_one m I t e))
      (t h ↦
       let x ≔ zmod_of_nat m t in
       let p : Id Bool (I x x) true.
         ≔ true_from_bool_nat (I x x)
             (le_from_id_upper 1 (state m (pattern_of m I) t zero.)
                (bool_nat (I x x))
                (cat Nat (state m (pattern_of m I) t zero.)
                   (neck_state m I t zero.) (bool_nat (I x x))
                   (pattern_of_state m k I c t zero.)
                   (neck_state_in m I t zero. ())) h) in
       let jn ≔ necklace_new m k I c x p in
       le_from_id_upper 1 (suc. (offset m (zmod_succ m x) (jn .fst)))
         (pattern_of m I x)
         (inv Nat (pattern_of m I x)
            (suc. (offset m (zmod_succ m x) (jn .fst)))
            (pattern_of_in m k I c x p (jn .fst) (jn .snd))) ())

def pattern_of_sets (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  (c : NecklaceOn m k I) (t : Nat)
  : Id (Fin (suc. m) → Bool) (pattern_set m (pattern_of m I) t)
      (I (zmod_of_nat m t))
  ≔ funext (Fin (suc. m)) Bool (pattern_set m (pattern_of m I) t)
      (I (zmod_of_nat m t))
      (r ↦
       let x ≔ zmod_of_nat m t in
       calc
         pattern_set m (pattern_of m I) t r
         = nat_pos (neck_state m I t (offset m x r))
             by ap nat_pos (pattern_of_state m k I c t (offset m x r))
         = nat_pos (bool_nat (I x (zmod_iter m (offset m x r) x)))
             by ap nat_pos
                  (neck_state_in m I t (offset m x r) (offset_le m x r))
         = nat_pos (bool_nat (I x r))
             by ap (z ↦ nat_pos (bool_nat (I x z))) (offset_iter m x r)
         = I x r
             by nat_pos_bool_nat (I x r) ∎)

def pattern_from_necklace (m k : Nat) (N : Necklace m k)
  : BoundedPattern m k
  ≔ (
  pattern_of m (N .fst),
  ((pattern_of_valid m k (N .fst) (N .snd), pattern_of_bounded m (N .fst)),
   calc
     balls m (pattern_of m (N .fst)) zero.
     = fin_count (suc. m) (pattern_set m (pattern_of m (N .fst)) zero.)
         by ← pattern_set_count m (pattern_of m (N .fst))
                (pattern_of_valid m k (N .fst) (N .snd))
                (pattern_of_bounded m (N .fst)) zero.
     = fin_count (suc. m) (N .fst none.)
         by ap (fin_count (suc. m))
              (pattern_of_sets m k (N .fst) (N .snd) zero.)
     = k
         by N .snd .fst none. ∎))

{` The two round trips. `}
def necklace_pattern_necklace (m k : Nat) (N : Necklace m k)
  : Id (Necklace m k) (necklace_of m k (pattern_from_necklace m k N)) N
  ≔ pair_id_from_fst (Fin (suc. m) → Fin (suc. m) → Bool) (NecklaceOn m k)
      (necklace_on_is_prop m k)
      (necklace_of m k (pattern_from_necklace m k N)) N
      (funext (Fin (suc. m)) (Fin (suc. m) → Bool)
         (necklace_sets m (pattern_of m (N .fst))) (N .fst)
         (x ↦
          cat (Fin (suc. m) → Bool)
            (necklace_sets m (pattern_of m (N .fst)) x)
            (N .fst (zmod_of_nat m (fin_val (suc. m) x))) (N .fst x)
            (pattern_of_sets m k (N .fst) (N .snd) (fin_val (suc. m) x))
            (ap (N .fst) (zmod_section m x))))

def pattern_set_self (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Nat)
  : Id Bool (pattern_set m a t (zmod_of_nat m t)) (nat_pos (throw m a t))
  ≔ calc
  pattern_set m a t (zmod_of_nat m t)
  = nat_pos (state m a t zero.)
      by ap (z ↦ nat_pos (state m a t z)) (offset_self m (zmod_of_nat m t))
  = nat_pos (nat_sign (throw m a t))
      by ap nat_pos (landing_from_valid m a v t)
  = nat_pos (throw m a t)
      by nat_pos_sign (throw m a t) ∎

def state_after_throw (m : Nat) (a : Siteswap m) (t h : Nat)
  (q : Id Nat (throw m a t) (suc. h))
  : Id Nat (state m a (suc. t) h) (suc. (state m a t (suc. h)))
  ≔ cat Nat (state m a (suc. t) h)
      (nat_add (state m a t (suc. h)) (nat_delta (throw m a t) (suc. h)))
      (suc. (state m a t (suc. h))) (state_succ m a t h)
      (ap (z ↦ nat_add (state m a t (suc. h)) z)
         (cat Nat (nat_delta (throw m a t) (suc. h))
            (nat_delta (suc. h) (suc. h)) 1
            (ap (z ↦ nat_delta z (suc. h)) q) (nat_delta_self h)))

def pattern_new (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : Bounded m a) (t h : Nat) (q : Id Nat (throw m a t) (suc. h))
  : New m (necklace_sets m a) (zmod_of_nat m t)
      (zmod_iter m h (zmod_of_nat m (suc. t)))
  ≔
  let I ≔ necklace_sets m a in
  let x ≔ zmod_of_nat m t in
  let y ≔ zmod_of_nat m (suc. t) in
  let r ≔ zmod_iter m h y in
  let hle : Le h m
    ≔ le_from_id (throw m a t) (suc. h) (suc. m) q (b (zmod_of_nat m t)) in
  (cat Bool (I y r) (pattern_set m a (suc. t) r) true.
     (happly (Fin (suc. m)) Bool (I y) (pattern_set m a (suc. t))
        (necklace_sets_of_nat m a (suc. t)) r)
     (cat Bool (pattern_set m a (suc. t) r)
        (nat_pos (state m a (suc. t) h)) true.
        (ap (z ↦ nat_pos (state m a (suc. t) z)) (offset_of_iter m y h hle))
        (nat_pos_true (state m a (suc. t) h)
           (le_from_id_upper 1 (suc. (state m a t (suc. h)))
              (state m a (suc. t) h)
              (inv Nat (state m a (suc. t) h) (suc. (state m a t (suc. h)))
                 (state_after_throw m a t h q)) ()))),
   match fin_dec (suc. m) r x [
   | inl. e ↦
       tr (Fin (suc. m))
         (z ↦ Id Bool (set_remove (suc. m) x (I x) z) false.) x r
         (inv (Fin (suc. m)) r x e) (set_remove_self (suc. m) x (I x))
   | inr. ne ↦ calc
       set_remove (suc. m) x (I x) r
       = I x r
           by set_remove_other (suc. m) x r (I x) ne
       = pattern_set m a t r
           by happly (Fin (suc. m)) Bool (I x) (pattern_set m a t)
                (necklace_sets_of_nat m a t) r
       = nat_pos (state m a t (suc. h))
           by ap (z ↦ nat_pos (state m a t z))
                (cat Nat (offset m x r) (suc. (offset m y r)) (suc. h)
                   (offset_succ m x r ne)
                   (ap (z ↦ suc. z) (offset_of_iter m y h hle)))
       = false.
           by nat_pos_false (state m a t (suc. h))
                (le_from_id (state m a (suc. t) h)
                   (suc. (state m a t (suc. h))) 1
                   (state_after_throw m a t h q)
                   (state_le_one_from_valid m a v (suc. t) h)) ∎])

def pattern_necklace_throw_at (m k : Nat) (p : BoundedPattern m k)
  (t : Nat) (h : Nat) (q : Id Nat (throw m (p .fst) t) h)
  : Id Nat (pattern_of m (necklace_sets m (p .fst)) (zmod_of_nat m t))
      (p .fst (zmod_of_nat m t))
  ≔
  let a ≔ p .fst in
  let I ≔ necklace_sets m a in
  let x ≔ zmod_of_nat m t in
  let self : Id Bool (I x x) (nat_pos h)
    ≔ cat Bool (I x x) (pattern_set m a t x) (nat_pos h)
        (happly (Fin (suc. m)) Bool (I x) (pattern_set m a t)
           (necklace_sets_of_nat m a t) x)
        (cat Bool (pattern_set m a t x) (nat_pos (throw m a t)) (nat_pos h)
           (pattern_set_self m a (p .snd .fst .fst) t) (ap nat_pos q)) in
  match h [
  | zero. ↦
      cat Nat (pattern_of m I x) zero. (a x) (pattern_of_out m I x self)
        (inv Nat (a x) zero. q)
  | suc. h ↦
      let y ≔ zmod_of_nat m (suc. t) in
      let hle : Le h m
        ≔ le_from_id (throw m a t) (suc. h) (suc. m) q (p .snd .fst .snd x)
        in
      calc
        pattern_of m I x
        = suc. (offset m y (zmod_iter m h y))
            by pattern_of_in m k I (necklace_of m k p .snd) x self
                 (zmod_iter m h y)
                 (pattern_new m a (p .snd .fst .fst) (p .snd .fst .snd) t h
                    q)
        = suc. h
            by ap (z ↦ suc. z) (offset_of_iter m y h hle)
        = a x
            by ← q ∎]

def bounded_pattern_on_is_prop (m k : Nat) (a : Siteswap m)
  : IsProp
      (Prod (Prod (Valid m a) (Bounded m a)) (Id Nat (balls m a zero.) k))
  ≔ prod_is_prop (Prod (Valid m a) (Bounded m a))
      (Id Nat (balls m a zero.) k)
      (prod_is_prop (Valid m a) (Bounded m a) (valid_is_prop m a)
         (bounded_is_prop m a)) (nat_is_set (balls m a zero.) k)

def pattern_necklace_pattern (m k : Nat) (p : BoundedPattern m k)
  : Id (BoundedPattern m k) (pattern_from_necklace m k (necklace_of m k p))
      p
  ≔ pair_id_from_fst (Siteswap m)
      (a ↦
       Prod (Prod (Valid m a) (Bounded m a)) (Id Nat (balls m a zero.) k))
      (bounded_pattern_on_is_prop m k)
      (pattern_from_necklace m k (necklace_of m k p)) p
      (funext (Fin (suc. m)) Nat (pattern_of m (necklace_sets m (p .fst)))
         (p .fst)
         (x ↦
          tr (Fin (suc. m))
            (y ↦
             Id Nat (pattern_of m (necklace_sets m (p .fst)) y) (p .fst y))
            (zmod_of_nat m (fin_val (suc. m) x)) x (zmod_section m x)
            (pattern_necklace_throw_at m k p (fin_val (suc. m) x)
               (throw m (p .fst) (fin_val (suc. m) x))
               (refl (throw m (p .fst) (fin_val (suc. m) x))))))

{` The correspondence. `}
def necklace_correspondence (m k : Nat) (N : Necklace m k)
  : Contr (Fibre (BoundedPattern m k) (Necklace m k) (necklace_of m k) N)
  ≔ contr_fibre_from_inverse (BoundedPattern m k) (Necklace m k)
      (necklace_is_set m k) (necklace_of m k) (pattern_from_necklace m k)
      (pattern_necklace_pattern m k) (necklace_pattern_necklace m k) N

def necklace_cases_of (m k : Nat) (p : BoundedPattern m k)
  : NecklaceByCases m k
  ≔ necklace_by_cases m k (necklace_of m k p)

def pattern_from_cases (m k : Nat) (N : NecklaceByCases m k)
  : BoundedPattern m k
  ≔ pattern_from_necklace m k (necklace_of_cases m k N)

def necklace_cases_correspondence (m k : Nat) (N : NecklaceByCases m k)
  : Contr
      (Fibre (BoundedPattern m k) (NecklaceByCases m k)
         (necklace_cases_of m k) N)
  ≔ contr_fibre_from_inverse (BoundedPattern m k) (NecklaceByCases m k)
      (necklace_cases_is_set m k) (necklace_cases_of m k)
      (pattern_from_cases m k)
      (p ↦
       cat (BoundedPattern m k)
         (pattern_from_cases m k (necklace_cases_of m k p))
         (pattern_from_necklace m k (necklace_of m k p)) p
         (ap (pattern_from_necklace m k)
            (necklace_cases_necklace m k (necklace_of m k p)))
         (pattern_necklace_pattern m k p))
      (N' ↦
       cat (NecklaceByCases m k)
         (necklace_cases_of m k (pattern_from_cases m k N'))
         (necklace_by_cases m k (necklace_of_cases m k N')) N'
         (ap (necklace_by_cases m k)
            (necklace_pattern_necklace m k (necklace_of_cases m k N')))
         (cases_necklace_cases m k N')) N

{` No balls, and n balls. `}
def empty_necklace (m : Nat) : Necklace m zero. ≔ (
  x r ↦ false.,
  (x ↦ fin_count_false (suc. m),
   x r h ↦
   match
     no_false_eq_true (set_remove_true (suc. m) x (s ↦ false.) r h .snd) [ ]))

def necklace_zero (m : Nat) : Contr (Necklace m zero.) ≔ (
  empty_necklace m,
  N ↦
    pair_id_from_fst (Fin (suc. m) → Fin (suc. m) → Bool)
      (NecklaceOn m zero.) (necklace_on_is_prop m zero.) N
      (empty_necklace m)
      (funext (Fin (suc. m)) (Fin (suc. m) → Bool) (N .fst) (x r ↦ false.)
         (x ↦
          funext (Fin (suc. m)) Bool (N .fst x) (r ↦ false.)
            (r ↦
             false_from_count_zero (suc. m) (N .fst x) (N .snd .fst x) r))))

def full_necklace (m : Nat) : Necklace m (suc. m) ≔ (
  x r ↦ true.,
  (x ↦ fin_count_true (suc. m), x r h ↦ refl true.))

def necklace_full (m : Nat) : Contr (Necklace m (suc. m)) ≔ (
  full_necklace m,
  N ↦
    pair_id_from_fst (Fin (suc. m) → Fin (suc. m) → Bool)
      (NecklaceOn m (suc. m)) (necklace_on_is_prop m (suc. m)) N
      (full_necklace m)
      (funext (Fin (suc. m)) (Fin (suc. m) → Bool) (N .fst) (x r ↦ true.)
         (x ↦
          funext (Fin (suc. m)) Bool (N .fst x) (r ↦ true.)
            (r ↦ true_from_count_full (suc. m) (N .fst x) (N .snd .fst x) r))))

def bounded_contr (m k : Nat) (h : Contr (Necklace m k))
  : Contr (BoundedPattern m k)
  ≔ (
  pattern_from_necklace m k (h .centre),
  p ↦
    cat (BoundedPattern m k) p
      (pattern_from_necklace m k (necklace_of m k p))
      (pattern_from_necklace m k (h .centre))
      (inv (BoundedPattern m k)
         (pattern_from_necklace m k (necklace_of m k p)) p
         (pattern_necklace_pattern m k p))
      (ap (pattern_from_necklace m k) (h .contract (necklace_of m k p))))

def bounded_zero (m : Nat) : Contr (BoundedPattern m zero.)
  ≔ bounded_contr m zero. (necklace_zero m)

def bounded_full (m : Nat) : Contr (BoundedPattern m (suc. m))
  ≔ bounded_contr m (suc. m) (necklace_full m)

def zero_ball_pattern (m : Nat) (p : BoundedPattern m zero.)
  : Id (Siteswap m) (p .fst) (r ↦ zero.)
  ≔ bounded_zero m .contract p .fst

def full_throw (m : Nat) (t : Fin (suc. m))
  : Id Nat (pattern_of m (x r ↦ true.) t) (suc. m)
  ≔ pattern_of_return m (suc. m) (x r ↦ true.) (full_necklace m .snd) t
      (refl true.) (refl true.)

def full_ball_pattern (m : Nat) (p : BoundedPattern m (suc. m))
  : Id (Siteswap m) (p .fst) (r ↦ suc. m)
  ≔ cat (Siteswap m) (p .fst) (pattern_of m (x r ↦ true.)) (r ↦ suc. m)
      (bounded_full m .contract p .fst)
      (funext (Fin (suc. m)) Nat (pattern_of m (x r ↦ true.)) (r ↦ suc. m)
         (full_throw m))

{` Bounded affine permutations. `}
def BelowShift (m : Nat) (g : AffinePerm m) : Type
  ≔ (i : Int) → IntLe (g .map i) (int_add i (pos. (suc. m)))

def below_shift_is_prop (m : Nat) (g : AffinePerm m)
  : IsProp (BelowShift m g)
  ≔ pi_is_prop Int (i ↦ IntLe (g .map i) (int_add i (pos. (suc. m))))
      (i ↦ int_le_prop (g .map i) (int_add i (pos. (suc. m))))

def BoundedValid (m : Nat) : Type
  ≔ Pair (Siteswap m) (a ↦ Prod (Valid m a) (Bounded m a))

def BoundedAffine (m : Nat) : Type
  ≔ Pair (AffinePerm m) (g ↦ Prod (Above m g) (BelowShift m g))

def below_of_bounded (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : Bounded m a)
  : BelowShift m (affine_of_siteswap m a v)
  ≔ i ↦
  let x ≔ a (zmod_of_int m i) in
  (nat_sub (suc. m) x,
   calc
     int_add (affine_of_siteswap m a v .map i) (pos. (nat_sub (suc. m) x))
     = int_add (int_add i (pos. x)) (pos. (nat_sub (suc. m) x))
         by ap (z ↦ int_add z (pos. (nat_sub (suc. m) x)))
              (affine_of_siteswap_map m a v i)
     = int_add i (pos. (nat_add x (nat_sub (suc. m) x)))
         by int_add_assoc i (pos. x) (pos. (nat_sub (suc. m) x))
     = int_add i (pos. (suc. m))
         by ap (z ↦ int_add i (pos. z))
              (cat Nat (nat_add x (nat_sub (suc. m) x))
                 (nat_add (nat_sub (suc. m) x) x) (suc. m)
                 (nat_add_comm x (nat_sub (suc. m) x))
                 (sub_add_from_le (suc. m) x (b (zmod_of_int m i)))) ∎)

def bounded_of_below (m : Nat) (g : AffinePerm m) (h : Above m g)
  (hb : BelowShift m g)
  : Bounded m (siteswap_of_affine m g h)
  ≔ r ↦
  let i : Int ≔ pos. (fin_val (suc. m) r) in
  let k ≔ h i .fst in
  let k' ≔ hb i .fst in
  le_from_id_upper k (nat_add k k') (suc. m)
    (ap plus_part
       (int_add_cancel_left i (pos. (nat_add k k')) (pos. (suc. m))
          (calc
             int_add i (pos. (nat_add k k'))
             = int_add (int_add i (pos. k)) (pos. k')
                 by ← int_add_assoc i (pos. k) (pos. k')
             = int_add (g .map i) (pos. k')
                 by ap (z ↦ int_add z (pos. k')) (h i .snd)
             = int_add i (pos. (suc. m))
                 by hb i .snd ∎))) (le_add_right k k k' (le_refl k))

def bounded_affine_of (m : Nat) (x : BoundedValid m) : BoundedAffine m ≔ (
  affine_of_siteswap m (x .fst) (x .snd .fst),
  (above_of_siteswap m (x .fst) (x .snd .fst),
   below_of_bounded m (x .fst) (x .snd .fst) (x .snd .snd)))

def bounded_valid_of (m : Nat) (y : BoundedAffine m) : BoundedValid m ≔ (
  siteswap_of_affine m (y .fst) (y .snd .fst),
  (valid_of_above m (y .fst) (y .snd .fst),
   bounded_of_below m (y .fst) (y .snd .fst) (y .snd .snd)))

def bounded_affine_equiv (m : Nat) (y : BoundedAffine m)
  : Contr
      (Fibre (BoundedValid m) (BoundedAffine m) (bounded_affine_of m) y)
  ≔ contr_fibre_from_inverse (BoundedValid m) (BoundedAffine m)
      (pair_is_set (AffinePerm m) (affine_is_set m)
         (g ↦ Prod (Above m g) (BelowShift m g))
         (g ↦
          prod_is_prop (Above m g) (BelowShift m g) (above_is_prop m g)
            (below_shift_is_prop m g))) (bounded_affine_of m)
      (bounded_valid_of m)
      (x ↦
       pair_id_from_fst (Siteswap m) (a ↦ Prod (Valid m a) (Bounded m a))
         (a ↦
          prod_is_prop (Valid m a) (Bounded m a) (valid_is_prop m a)
            (bounded_is_prop m a))
         (bounded_valid_of m (bounded_affine_of m x)) x
         (valid_of_affine_of_valid m (x .fst, x .snd .fst) .fst))
      (y ↦
       pair_id_from_fst (AffinePerm m)
         (g ↦ Prod (Above m g) (BelowShift m g))
         (g ↦
          prod_is_prop (Above m g) (BelowShift m g) (above_is_prop m g)
            (below_shift_is_prop m g))
         (bounded_affine_of m (bounded_valid_of m y)) y
         (affine_of_valid_of_affine m (y .fst, y .snd .fst) .fst)) y

{` Examples: 330, 312, 000 and 333. `}
def fin_list (A : Type) (n : Nat) (f : Fin n → A) : List A ≔ match n [
| zero. ↦ nil.
| suc. n ↦ cons. (f none.) (fin_list A n (r ↦ f (some. r)))]

def necklace_list (m : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  : List (List Bool)
  ≔ fin_list (List Bool) (suc. m) (x ↦ fin_list Bool (suc. m) (I x))

def set3 (b0 b1 b2 : Bool) (r : Fin 3) : Bool ≔ match r [
| none. ↦ b0
| some. r ↦ match r [ none. ↦ b1 | some. _ ↦ b2 ]]

def neck3 (A B C : Fin 3 → Bool) (x : Fin 3) : Fin 3 → Bool ≔ match x [
| none. ↦ A
| some. x ↦ match x [ none. ↦ B | some. _ ↦ C ]]

def b_list (x y z : Bool) : List Bool ≔ cons. x (cons. y (cons. z nil.))

def n_list (x y z : Nat) : List Nat ≔ cons. x (cons. y (cons. z nil.))

def necklaces_of_patterns
  : Prod
      (Id (List (List Bool))
         (necklace_list 2 (necklace_sets 2 (ss3 3 3 0)))
         (cons. (b_list true. true. false.)
            (cons. (b_list true. true. false.)
               (cons. (b_list true. true. false.) nil.))))
      (Prod
         (Id (List (List Bool))
            (necklace_list 2 (necklace_sets 2 (ss3 3 1 2)))
            (cons. (b_list true. true. false.)
               (cons. (b_list true. true. false.)
                  (cons. (b_list true. false. true.) nil.))))
         (Prod
            (Id (List (List Bool))
               (necklace_list 2 (necklace_sets 2 (ss3 0 0 0)))
               (cons. (b_list false. false. false.)
                  (cons. (b_list false. false. false.)
                     (cons. (b_list false. false. false.) nil.))))
            (Id (List (List Bool))
               (necklace_list 2 (necklace_sets 2 (ss3 3 3 3)))
               (cons. (b_list true. true. true.)
                  (cons. (b_list true. true. true.)
                     (cons. (b_list true. true. true.) nil.))))))
  ≔ (refl _, (refl _, (refl _, refl _)))

def patterns_of_necklaces
  : Prod
      (Id (List Nat)
         (tabulate 3
            (throw 2
               (pattern_of 2
                  (neck3 (set3 true. true. false.)
                     (set3 true. true. false.) (set3 true. true. false.)))))
         (n_list 3 3 0))
      (Prod
         (Id (List Nat)
            (tabulate 3
               (throw 2
                  (pattern_of 2
                     (neck3 (set3 true. true. false.)
                        (set3 true. true. false.) (set3 true. false. true.)))))
            (n_list 3 1 2))
         (Prod
            (Id (List Nat)
               (tabulate 3 (throw 2 (pattern_of 2 (x r ↦ false.))))
               (n_list 0 0 0))
            (Id (List Nat)
               (tabulate 3 (throw 2 (pattern_of 2 (x r ↦ true.))))
               (n_list 3 3 3))))
  ≔ (refl _, (refl _, (refl _, refl _)))

{` Counting by enumeration. `}
def sum_fun (A : Type) (sa : (A → Nat) → Nat) (n : Nat)
  (f : (Fin n → A) → Nat)
  : Nat
  ≔ match n [
| zero. ↦ f (r ↦ match r [ ])
| suc. n ↦
    sa
      (x ↦
       sum_fun A sa n (v ↦ f (r ↦ match r [ none. ↦ x | some. r ↦ v r ])))]

def sum_bool (f : Bool → Nat) : Nat ≔ nat_add (f false.) (f true.)

def sum_upto (B : Nat) (f : Nat → Nat) : Nat ≔ nat_sum (suc. B) f

def count_bounded_all (m : Nat) : Nat
  ≔ sum_fun Nat (sum_upto (suc. m)) (suc. m)
      (a ↦ dec_elim (Valid m a) Nat (valid_dec m a) 1 zero.)

def necklace_dec (m k : Nat) (I : Fin (suc. m) → Fin (suc. m) → Bool)
  : Dec (NecklaceOn m k I)
  ≔ dec_prod ((t : Fin (suc. m)) → Id Nat (fin_count (suc. m) (I t)) k)
      ((t : Fin (suc. m))
       → Sub (suc. m) (set_remove (suc. m) t (I t)) (I (zmod_succ m t)))
      (fin_forall_dec (suc. m) (t ↦ Id Nat (fin_count (suc. m) (I t)) k)
         (t ↦ nat_dec (fin_count (suc. m) (I t)) k))
      (fin_forall_dec (suc. m)
         (t ↦
          Sub (suc. m) (set_remove (suc. m) t (I t)) (I (zmod_succ m t)))
         (t ↦
          sub_dec (suc. m) (set_remove (suc. m) t (I t))
            (I (zmod_succ m t))))

def sum_subsets (n k : Nat) (f : (Fin n → Bool) → Nat) : Nat ≔ match n [
| zero. ↦ match k [ zero. ↦ f (r ↦ match r [ ]) | suc. _ ↦ zero. ]
| suc. n ↦
    nat_add
      (sum_subsets n k
         (v ↦ f (r ↦ match r [ none. ↦ false. | some. r ↦ v r ])))
      (match k [
       | zero. ↦ zero.
       | suc. k ↦
           sum_subsets n k
             (v ↦ f (r ↦ match r [ none. ↦ true. | some. r ↦ v r ]))])]

def count_necklaces (m k : Nat) : Nat
  ≔ sum_fun (Fin (suc. m) → Bool) (sum_subsets (suc. m) k) (suc. m)
      (I ↦ dec_elim (NecklaceOn m k I) Nat (necklace_dec m k I) 1 zero.)

def bounded_counts
  : Prod (Id Nat (count_bounded_all 0) 2)
      (Prod (Id Nat (count_bounded_all 1) 5)
         (Id Nat (count_bounded_all 2) 16))
  ≔ (refl _, (refl _, refl _))

def necklace_counts
  : Prod (Id Nat (count_necklaces 2 0) 1)
      (Prod (Id Nat (count_necklaces 2 1) 7)
         (Prod (Id Nat (count_necklaces 2 2) 7)
            (Id Nat (count_necklaces 2 3) 1)))
  ≔ (refl _, (refl _, (refl _, refl _)))
