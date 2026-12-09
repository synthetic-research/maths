{` Juggling cards, and the number of siteswaps with at most b balls.

Buhler, Eisenbud, Graham and Wright counted the valid siteswaps of period
n = m + 1 with at most b balls: there are (b + 1)ⁿ of them. Here the
count comes from a one-to-one correspondence with the vectors of n cards
in {0, …, b}, the juggling cards of Ehrenborg and Readdy.

Cards. Raising every throw by one gives a pattern with one ball more, in
which a ball is thrown at every beat. Just after the throw at beat t, the
balls in the air land at distinct beats, and the card at t is the rank of
the landing beat of the thrown ball among theirs, counting from 0.
Raising moves every landing one beat later, so in terms of the siteswap
a the card is the number of balls in the air at t that land before
t + a t (card). It depends only on the residue of t (card_zmod, cards).
No card exceeds the number of balls in the air (card_le_balls), and at a
residue with the largest throw every ball in the air lands before the
thrown one (state_beyond_throws, card_of_largest_throw). So the number of
balls of a valid siteswap is its largest card (balls_largest_card): it
has b balls exactly when no card exceeds b and some card is b (Largest,
largest_card_from_balls, balls_from_largest_card).

Decoding. Cards c, one at each residue, determine the pattern through
the periodic process that inserts each thrown ball at its rank. Follow
one ball after raising. When its rank is 0, it is the next to land.
Otherwise, at the next beat the ball of rank 0 lands and is thrown again
at rank c, the card there, so a ball of rank j + 1 moves to rank j if
j < c, and stays at rank j + 1 if not (next_rank). Its flight is the
number of beats until its rank is 0 (Flight), and the throw at residue r
is the flight of the ball thrown there, which has rank c r
(siteswap_of_cards). Throws can exceed the period, so the flight is
counted with a bound on the number of beats (fly). Flight m c r k h
states that the bound h + 1 gives h, so that the count stopped by
itself, and then every larger bound gives h too (fly_flight). The bound
(m + 1)·k + 1 suffices when k is at most the card at r (flight_exists):
within m + 1 beats the ball comes to a residue whose card is at least its
rank, r itself at the latest (zmod_iter_order), and there its rank goes
down by one (flight_wait). So the throw at r is at most (m + 1)·(c r)
(siteswap_of_cards_le).

The decoded siteswap is valid (valid_of_cards). A ball of higher rank has
a longer flight (flight_lt), so a flight determines the rank
(flight_rank_injective). At each beat the balls already in the air move
to ranks other than the card, the rank of the thrown ball (flight_step,
next_rank_neq). So if the balls thrown at s and at a later beat t landed
together, then at t the first would have a rank other than the card, and
the same flight as the second (flight_along, no_collision_of_cards).

The two constructions are inverse. After raising, ahead m a t h counts
the balls in the air just after the throw at t that land within h beats:
those in the air at t that land before t + h, and the thrown ball if
a t < h (ahead). The card at t is its value at a t (card_ahead). From one
beat to the next, the ball that lands first leaves and the thrown ball
arrives (ahead_succ, from state_succ and landing_from_valid of
siteswap.ny), as in the rank step. So for a valid siteswap whose throws
are the flights of c, a ball of rank k at t with flight h has k balls
ahead of it within h beats (ahead_of_flight), and the cards of the
decoded siteswap are c (cards_of_siteswap_of_cards). Conversely, for a
valid siteswap, the ball in the air just after the throw at t that lands
at t + h before raising has rank ahead m a t h and flight h for the cards
of a (flight_of_ahead). No ball in the air lands where the thrown ball
does (no_landing_at_throw), so the counts step as the ranks do. At h = a t
it is the thrown ball, so decoding the cards gives a back
(siteswap_of_cards_of_siteswap).

The count. Cards at most b decode to a siteswap with at most b balls
(balls_of_cards_le), so the valid siteswaps with at most b balls
(ValidLe) correspond one to one to the vectors Fin (m + 1) → Fin (b + 1)
(cards_le, valid_of_cards_le, cards_equiv), and there are
(b + 1)^(m + 1) of them (count_le), by cardinality.ny. Those with
exactly b balls (ValidEq) and those with fewer (ValidLt) make up those
with at most b (valid_join_bijective). Fewer than b + 1 balls is at most
b, by definition, and none has fewer than 0, so b^(m + 1) have fewer than
b (count_lt), and cancelling them leaves (b + 1)^(m + 1) − b^(m + 1) with
exactly b (count_eq, card_sum_cancel).

Period one. With period 1 and card c, the rank of every ball goes down by
one at each beat until it is 0, so the thrown ball lands c beats later,
and the siteswap c of period 1 has card c (flight_constant,
siteswap_of_cards_one, cards_one).

Examples. 531 has cards 3, 2 and 1, and 441 has cards 3, 3 and 1;
decoding gives them back. 000 has cards 0, 0 and 0, and 02 has cards 0
and 1. In period 2, the cards (0, 0), (0, 1), (0, 2), (1, 0), (1, 1),
(1, 2), (2, 0), (2, 1) and (2, 2) decode to 00, 02, 04, 20, 11, 13, 40,
31 and 22, the nine siteswaps with at most 2 balls. The count gives 3
siteswaps of period 2 with exactly 1 ball, 19 of period 3 and 65 of
period 4 with exactly 2, and 64 of period 3 with at most 3 balls, 37 of
them with exactly 3. Running through all candidates gives 3, 19 and 65
again, without the cards: a valid siteswap of period n with b balls has
throws adding up to n·b (average_from_valid), and among the vectors of n
numbers adding up to n·b, those that are valid with b balls are counted
(count_by_enumeration). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/zmod"
import "../../lib/perm"
import "../../lib/cardinality"
import "siteswap"

{` Cards. `}
def card (m : Nat) (a : Siteswap m) (t : Nat) : Nat
  ≔ nat_sum (throw m a t) (state m a t)

def cards (m : Nat) (a : Siteswap m) (r : Fin (suc. m)) : Nat
  ≔ card m a (fin_val (suc. m) r)

def card_zmod (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (cards m a (zmod_of_nat m t)) (card m a t)
  ≔
  let u ≔ fin_val (suc. m) (zmod_of_nat m t) in
  let p ≔ zmod_section m (zmod_of_nat m t) in
  cat Nat (nat_sum (throw m a u) (state m a u))
    (nat_sum (throw m a t) (state m a u)) (card m a t)
    (ap (K ↦ nat_sum K (state m a u)) (ap a p))
    (nat_sum_ext (throw m a t) (state m a u) (state m a t)
       (state_id_from_zmod m a u t p))

def card_le_balls (m : Nat) (a : Siteswap m) (t : Nat)
  : Le (card m a t) (balls m a t)
  ≔ nat_sum_mono (throw m a t) (window m a) (state m a t) (throw_le m a t)

{` The number of balls is the largest card. `}
def state_beyond_throws (m : Nat) (a : Siteswap m) (H : Nat)
  (hmax : (r : Fin (suc. m)) → Le (a r) H) (t e : Nat) (h : Le H e)
  : Id Nat (state m a t e) zero.
  ≔ nat_sum_zero_from (window m a)
      (d ↦ nat_delta (history m a t d) (suc. (nat_add e d)))
      (d ↦
       nat_delta_from_lt (history m a t d) (suc. (nat_add e d))
         (le_trans (history m a t d) H (nat_add e d)
            (hmax (back m (zmod_of_nat m t) d))
            (le_trans H e (nat_add e d) h (le_add_right e e d (le_refl e)))))

def card_of_largest_throw (m : Nat) (a : Siteswap m) (r : Fin (suc. m))
  (hmax : (s : Fin (suc. m)) → Le (a s) (a r))
  : Id Nat (cards m a r) (balls m a (fin_val (suc. m) r))
  ≔
  let t ≔ fin_val (suc. m) r in
  let H ≔ throw m a t in
  let eH : Id Nat (a r) H
    ≔ ap a (inv (Fin (suc. m)) (zmod_of_nat m t) r (zmod_section m r)) in
  inv Nat (balls m a t) (cards m a r)
    (nat_sum_eq_from_zero H (window m a) (state m a t) (throw_le m a t)
       (e le ↦
        state_beyond_throws m a H
          (s ↦ le_from_id_upper (a s) (a r) H eH (hmax s)) t e le))

def balls_largest_card (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Prod ((r : Fin (suc. m)) → Le (cards m a r) (balls m a zero.))
      (Pair (Fin (suc. m)) (r ↦ Id Nat (cards m a r) (balls m a zero.)))
  ≔ (
  r ↦
    le_from_id_upper (cards m a r) (balls m a (fin_val (suc. m) r))
      (balls m a zero.) (balls_from_valid m a v (fin_val (suc. m) r))
      (card_le_balls m a (fin_val (suc. m) r)),
  let w ≔ fin_argmax m a in
  (w .fst,
   cat Nat (cards m a (w .fst)) (balls m a (fin_val (suc. m) (w .fst)))
     (balls m a zero.) (card_of_largest_throw m a (w .fst) (w .snd))
     (balls_from_valid m a v (fin_val (suc. m) (w .fst)))))

def Largest (m : Nat) (c : Fin (suc. m) → Nat) (b : Nat) : Type
  ≔ Prod ((r : Fin (suc. m)) → Le (c r) b)
      (Pair (Fin (suc. m)) (r ↦ Id Nat (c r) b))

def largest_card_from_balls (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : Nat) (e : Id Nat (balls m a zero.) b)
  : Largest m (cards m a) b
  ≔
  let w ≔ balls_largest_card m a v in
  (r ↦ le_from_id_upper (cards m a r) (balls m a zero.) b e (w .fst r),
   (w .snd .fst,
    cat Nat (cards m a (w .snd .fst)) (balls m a zero.) b (w .snd .snd) e))

def balls_from_largest_card (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : Nat) (l : Largest m (cards m a) b)
  : Id Nat (balls m a zero.) b
  ≔
  let w ≔ balls_largest_card m a v in
  le_antisym (balls m a zero.) b
    (le_from_id (cards m a (w .snd .fst)) (balls m a zero.) b (w .snd .snd)
       (l .fst (w .snd .fst)))
    (le_from_id (cards m a (l .snd .fst)) b (balls m a zero.) (l .snd .snd)
       (w .fst (l .snd .fst)))

{` The rank step. `}
def next_rank (c j : Nat) : Nat ≔ match c, j [
| zero., _ ↦ suc. j
| suc. _, zero. ↦ zero.
| suc. c, suc. j ↦ suc. (next_rank c j)]

def next_rank_lt (c j : Nat) (h : Le (suc. j) c) : Id Nat (next_rank c j) j
  ≔ match c, j [
| zero., _ ↦ match h [ ]
| suc. _, zero. ↦ refl zero.
| suc. c, suc. j ↦ suc. (next_rank_lt c j h)]

def next_rank_ge (c j : Nat) (h : Le c j) : Id Nat (next_rank c j) (suc. j)
  ≔ match c, j [
| zero., _ ↦ refl (suc. j)
| suc. _, zero. ↦ match h [ ]
| suc. c, suc. j ↦ suc. (next_rank_ge c j h)]

def next_rank_mono (c j j' : Nat) (h : Le (suc. j) j')
  : Le (suc. (next_rank c j)) (next_rank c j')
  ≔ match c, j, j' [
| zero., _, _ ↦ h
| suc. _, zero., zero. ↦ match h [ ]
| suc. _, zero., suc. _ ↦ ()
| suc. _, suc. _, zero. ↦ match h [ ]
| suc. c, suc. j, suc. j' ↦ next_rank_mono c j j' h]

def next_rank_neq (c j : Nat) (p : Id Nat (next_rank c j) c) : Empty
  ≔ match c, j [
| zero., _ ↦ no_suc_eq_zero j p
| suc. c, zero. ↦ no_zero_eq_suc c p
| suc. c, suc. j ↦ next_rank_neq c j (suc_injective (next_rank c j) c p)]

def next_rank_bound (c j b : Nat) (hc : Le c b) (hl : Le (next_rank c j) b)
  : Le (suc. j) b
  ≔ match c, j [
| zero., _ ↦ hl
| suc. c, zero. ↦ le_trans 1 (suc. c) b () hc
| suc. c, suc. j ↦ match b [
  | zero. ↦ match hc [ ]
  | suc. b ↦ next_rank_bound c j b hc hl]]

{` Flights. `}
def fly (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m)) (k F : Nat)
  : Nat
  ≔ match F [
| zero. ↦ zero.
| suc. F ↦ match k [
  | zero. ↦ zero.
  | suc. j ↦
      suc. (fly m c (zmod_succ m r) (next_rank (c (zmod_succ m r)) j) F)]]

def Flight (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k h : Nat)
  : Type
  ≔ Id Nat (fly m c r k (suc. h)) h

def flight_zero (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  : Flight m c r zero. zero.
  ≔ refl zero.

def flight_suc (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (j h : Nat)
  (f : Flight m c (zmod_succ m r) (next_rank (c (zmod_succ m r)) j) h)
  : Flight m c r (suc. j) (suc. h)
  ≔ suc. f

def flight_pred (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (j h : Nat) (f : Flight m c r (suc. j) (suc. h))
  : Flight m c (zmod_succ m r) (next_rank (c (zmod_succ m r)) j) h
  ≔ suc_injective
      (fly m c (zmod_succ m r) (next_rank (c (zmod_succ m r)) j) (suc. h))
      h f

def flight_step (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k h : Nat) (f : Flight m c r k (suc. h))
  : Pair Nat
      (k' ↦
       Prod (Flight m c (zmod_succ m r) k' h)
         (Not (Id Nat k' (c (zmod_succ m r)))))
  ≔ match k [
| zero. ↦ match no_zero_eq_suc h f [ ]
| suc. j ↦ (
    next_rank (c (zmod_succ m r)) j,
    (flight_pred m c r j h f, next_rank_neq (c (zmod_succ m r)) j))]

def fly_flight (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k h : Nat) (f : Flight m c r k h) (F : Nat) (b : Le (suc. h) F)
  : Id Nat (fly m c r k F) h
  ≔ match F [
| zero. ↦ match b [ ]
| suc. F ↦ match k [
  | zero. ↦ f
  | suc. j ↦ match h [
    | zero. ↦ match no_suc_eq_zero zero. f [ ]
    | suc. h ↦
        suc.
          (fly_flight m c (zmod_succ m r) (next_rank (c (zmod_succ m r)) j)
             h (flight_pred m c r j h f) F b)]]]

def flight_unique (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k h h' : Nat) (f : Flight m c r k h) (f' : Flight m c r k h')
  : Id Nat h h'
  ≔ cat Nat h (fly m c r k (suc. (nat_add h h'))) h'
      (inv Nat (fly m c r k (suc. (nat_add h h'))) h
         (fly_flight m c r k h f (suc. (nat_add h h'))
            (le_add_right h h h' (le_refl h))))
      (fly_flight m c r k h' f' (suc. (nat_add h h')) (le_add_left h h'))

def flight_lt (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k k' h h' : Nat) (f : Flight m c r k h) (f' : Flight m c r k' h')
  (lt : Le (suc. k) k')
  : Le (suc. h) h'
  ≔ match k' [
| zero. ↦ match lt [ ]
| suc. j' ↦ match h' [
  | zero. ↦ match no_suc_eq_zero zero. f' [ ]
  | suc. h' ↦ match k [
    | zero. ↦ match h [
      | zero. ↦ ()
      | suc. h ↦ match no_zero_eq_suc h f [ ]]
    | suc. j ↦ match h [
      | zero. ↦ match no_suc_eq_zero zero. f [ ]
      | suc. h ↦
          flight_lt m c (zmod_succ m r) (next_rank (c (zmod_succ m r)) j)
            (next_rank (c (zmod_succ m r)) j') h h'
            (flight_pred m c r j h f) (flight_pred m c r j' h' f')
            (next_rank_mono (c (zmod_succ m r)) j j' lt)]]]]

def flight_rank_injective (m : Nat) (c : Fin (suc. m) → Nat)
  (r : Fin (suc. m)) (k k' h : Nat) (f : Flight m c r k h)
  (f' : Flight m c r k' h)
  : Id Nat k k'
  ≔ match le_dec (suc. k) k' [
| inl. lt ↦ match no_suc_le_self h (flight_lt m c r k k' h h f f' lt) [ ]
| inr. nlt ↦ match le_dec (suc. k') k [
  | inl. lt ↦ match no_suc_le_self h (flight_lt m c r k' k h h f' f lt) [ ]
  | inr. nlt' ↦
      le_antisym k k' (lt_from_not_le (suc. k') k nlt')
        (lt_from_not_le (suc. k) k' nlt)]]

def flight_rank_le (m : Nat) (c : Fin (suc. m) → Nat) (b : Nat)
  (hc : (r : Fin (suc. m)) → Le (c r) b) (r : Fin (suc. m)) (k h : Nat)
  (f : Flight m c r k h)
  : Le k b
  ≔ match k [
| zero. ↦ ()
| suc. j ↦ match h [
  | zero. ↦ match no_suc_eq_zero zero. f [ ]
  | suc. h ↦
      next_rank_bound (c (zmod_succ m r)) j b (hc (zmod_succ m r))
        (flight_rank_le m c b hc (zmod_succ m r)
           (next_rank (c (zmod_succ m r)) j) h (flight_pred m c r j h f))]]

{` Every flight ends. `}
def FlightWithin (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k B : Nat)
  : Type
  ≔ Pair Nat (h ↦ Prod (Flight m c r k h) (Le h B))

def flight_wait (m : Nat) (c : Fin (suc. m) → Nat) (j : Nat)
  (H : (r : Fin (suc. m)) → Le j (c r)
       → FlightWithin m c r j (nat_mul (suc. m) j)) (i : Nat)
  (r : Fin (suc. m)) (big : Le (suc. j) (c (zmod_iter m (suc. i) r)))
  : FlightWithin m c r (suc. j) (nat_add (nat_mul (suc. m) j) (suc. i))
  ≔
  let r1 ≔ zmod_succ m r in
  match le_dec (suc. j) (c r1) [
  | inl. lt ↦
      let w ≔ H r1 (le_trans j (suc. j) (c r1) (le_suc j) lt) in
      (suc. (w .fst),
       (flight_suc m c r j (w .fst)
          (tr Nat (x ↦ Flight m c r1 x (w .fst)) j (next_rank (c r1) j)
             (inv Nat (next_rank (c r1) j) j (next_rank_lt (c r1) j lt))
             (w .snd .fst)),
        le_add_right (w .fst) (nat_mul (suc. m) j) i (w .snd .snd)))
  | inr. nlt ↦ match i [
    | zero. ↦ match nlt big [ ]
    | suc. i ↦
        let w
          ≔ flight_wait m c j H i r1
              (tr (Fin (suc. m)) (x ↦ Le (suc. j) (c x))
                 (zmod_iter m (suc. (suc. i)) r) (zmod_iter m (suc. i) r1)
                 (inv (Fin (suc. m)) (zmod_iter m (suc. i) r1)
                    (zmod_iter m (suc. (suc. i)) r)
                    (zmod_iter_succ m (suc. i) r)) big) in
        (suc. (w .fst),
         (flight_suc m c r j (w .fst)
            (tr Nat (x ↦ Flight m c r1 x (w .fst)) (suc. j)
               (next_rank (c r1) j)
               (inv Nat (next_rank (c r1) j) (suc. j)
                  (next_rank_ge (c r1) j
                     (lt_from_not_le (suc. j) (c r1) nlt))) (w .snd .fst)),
          w .snd .snd))]]

def flight_exists (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k : Nat) (hk : Le k (c r))
  : FlightWithin m c r k (nat_mul (suc. m) k)
  ≔ match k [
| zero. ↦ (zero., (flight_zero m c r, ()))
| suc. j ↦
    flight_wait m c j (r' hj ↦ flight_exists m c r' j hj) m r
      (tr (Fin (suc. m)) (x ↦ Le (suc. j) (c x)) r (zmod_iter m (suc. m) r)
         (inv (Fin (suc. m)) (zmod_iter m (suc. m) r) r
            (zmod_iter_order m r)) hk)]

{` Decoding. `}
def siteswap_of_cards (m : Nat) (c : Fin (suc. m) → Nat) : Siteswap m
  ≔ r ↦ fly m c r (c r) (suc. (nat_mul (suc. m) (c r)))

def flight_of_cards (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  : Flight m c r (c r) (siteswap_of_cards m c r)
  ≔
  let w ≔ flight_exists m c r (c r) (le_refl (c r)) in
  tr Nat (x ↦ Flight m c r (c r) x) (w .fst) (siteswap_of_cards m c r)
    (inv Nat (siteswap_of_cards m c r) (w .fst)
       (fly_flight m c r (c r) (w .fst) (w .snd .fst)
          (suc. (nat_mul (suc. m) (c r))) (w .snd .snd))) (w .snd .fst)

def siteswap_of_cards_le (m : Nat) (c : Fin (suc. m) → Nat)
  (r : Fin (suc. m))
  : Le (siteswap_of_cards m c r) (nat_mul (suc. m) (c r))
  ≔
  let w ≔ flight_exists m c r (c r) (le_refl (c r)) in
  le_from_id (w .fst) (siteswap_of_cards m c r) (nat_mul (suc. m) (c r))
    (flight_unique m c r (c r) (w .fst) (siteswap_of_cards m c r)
       (w .snd .fst) (flight_of_cards m c r)) (w .snd .snd)

{` The decoded siteswap is valid. `}
def flight_along (m : Nat) (c : Fin (suc. m) → Nat) (s i h : Nat)
  (e : Id Nat (nat_add h i) (siteswap_of_cards m c (zmod_of_nat m s)))
  : Pair Nat (k ↦ Flight m c (zmod_of_nat m (nat_add s i)) k h)
  ≔ match i [
| zero. ↦ (
    c (zmod_of_nat m s),
    tr Nat (x ↦ Flight m c (zmod_of_nat m s) (c (zmod_of_nat m s)) x)
      (siteswap_of_cards m c (zmod_of_nat m s)) h
      (inv Nat h (siteswap_of_cards m c (zmod_of_nat m s)) e)
      (flight_of_cards m c (zmod_of_nat m s)))
| suc. i ↦
    let w
      ≔ flight_along m c s i (suc. h)
          (cat Nat (nat_add (suc. h) i) (suc. (nat_add h i))
             (siteswap_of_cards m c (zmod_of_nat m s))
             (nat_add_suc_left h i) e) in
    let st
      ≔ flight_step m c (zmod_of_nat m (nat_add s i)) (w .fst) h (w .snd)
      in
    (st .fst, st .snd .fst)]

def no_collision_of_cards (m : Nat) (c : Fin (suc. m) → Nat) (s d : Nat)
  (e : Id Nat (land m (siteswap_of_cards m c) s)
         (land m (siteswap_of_cards m c) (nat_add s (suc. d))))
  : Empty
  ≔
  let a ≔ siteswap_of_cards m c in
  let t ≔ nat_add s (suc. d) in
  let x ≔ a (zmod_of_nat m s) in
  let y ≔ a (zmod_of_nat m t) in
  let p : Id Nat x (nat_add (suc. d) y)
    ≔ nat_add_cancel_left s x (nat_add (suc. d) y)
        (cat Nat (nat_add s x) (nat_add t y)
           (nat_add s (nat_add (suc. d) y)) e (nat_add_assoc s (suc. d) y))
    in
  let q : Id Nat (nat_add (suc. y) d) x ≔ calc
    nat_add (suc. y) d
    = suc. (nat_add y d)
        by nat_add_suc_left y d
    = nat_add (suc. d) y
        by nat_add_comm y (suc. d)
    = x
        by inv Nat x (nat_add (suc. d) y) p ∎ in
  let w ≔ flight_along m c s d (suc. y) q in
  let st
    ≔ flight_step m c (zmod_of_nat m (nat_add s d)) (w .fst) y (w .snd) in
  let ne : Not (Id Nat (st .fst) (c (zmod_of_nat m t))) ≔ st .snd .snd in
  ne
    (flight_rank_injective m c (zmod_of_nat m t) (st .fst)
       (c (zmod_of_nat m t)) y (st .snd .fst)
       (flight_of_cards m c (zmod_of_nat m t)))

def valid_of_cards (m : Nat) (c : Fin (suc. m) → Nat)
  : Valid m (siteswap_of_cards m c)
  ≔ s t e ↦
  let a ≔ siteswap_of_cards m c in
  match le_dec (suc. s) t [
  | inl. lt ↦
      let w ≔ lt_split s t lt in
      match
        no_collision_of_cards m c s (w .fst)
          (tr Nat (x ↦ Id Nat (land m a s) (land m a x)) t
             (nat_add s (suc. (w .fst))) (w .snd) e) [ ]
  | inr. nlt ↦ match le_dec (suc. t) s [
    | inl. lt ↦
        let w ≔ lt_split t s lt in
        match
          no_collision_of_cards m c t (w .fst)
            (tr Nat (x ↦ Id Nat (land m a t) (land m a x)) s
               (nat_add t (suc. (w .fst))) (w .snd)
               (inv Nat (land m a s) (land m a t) e)) [ ]
    | inr. nlt' ↦
        le_antisym s t (lt_from_not_le (suc. t) s nlt')
          (lt_from_not_le (suc. s) t nlt)]]

{` Balls ahead. `}
def ahead (m : Nat) (a : Siteswap m) (t h : Nat) : Nat
  ≔ nat_add (nat_sum h (state m a t)) (nat_lt_ind (throw m a t) h)

def ahead_zero (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (ahead m a t zero.) zero.
  ≔ ap (nat_add zero.) (nat_lt_ind_zero (throw m a t))

def card_ahead (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (ahead m a t (throw m a t)) (card m a t)
  ≔ ap (nat_add (card m a t))
      (nat_lt_ind_from_le (throw m a t) (throw m a t)
         (le_refl (throw m a t)))

def ahead_succ (m : Nat) (a : Siteswap m) (v : Valid m a) (t h : Nat)
  : Id Nat (suc. (ahead m a (suc. t) h))
      (nat_add (ahead m a t (suc. h)) (nat_lt_ind (throw m a (suc. t)) h))
  ≔
  let S ≔ state m a t in
  let x ≔ throw m a t in
  let A ≔ nat_sum h (e ↦ S (suc. e)) in
  let D ≔ nat_sum h (e ↦ nat_delta x (suc. e)) in
  let I ≔ nat_lt_ind x (suc. h) in
  let L ≔ nat_lt_ind (throw m a (suc. t)) h in
  calc
    (suc. (nat_add (nat_sum h (state m a (suc. t))) L) : Nat)
    = suc. (nat_add (nat_add A D) L)
        by ap (y ↦ suc. (nat_add y L))
             (cat Nat (nat_sum h (state m a (suc. t)))
                (nat_sum h
                   (e ↦ nat_add (S (suc. e)) (nat_delta x (suc. e))))
                (nat_add A D)
                (nat_sum_ext h (state m a (suc. t))
                   (e ↦ nat_add (S (suc. e)) (nat_delta x (suc. e)))
                   (state_succ m a t))
                (nat_sum_add h (e ↦ S (suc. e)) (e ↦ nat_delta x (suc. e))))
    = nat_add (nat_add A (suc. D)) L
        by inv Nat (nat_add (suc. (nat_add A D)) L)
             (suc. (nat_add (nat_add A D) L))
             (nat_add_suc_left (nat_add A D) L)
    = nat_add (nat_add A (nat_add I (nat_sign x))) L
        by ap (y ↦ nat_add (nat_add A y) L) (delta_sum_lt h x)
    = nat_add (nat_add (nat_add (nat_sign x) A) I) L
        by ap (y ↦ nat_add y L)
             (calc
                nat_add A (nat_add I (nat_sign x))
                = nat_add A (nat_add (nat_sign x) I)
                    by ap (nat_add A) (nat_add_comm I (nat_sign x))
                = nat_add (nat_add A (nat_sign x)) I
                    by inv Nat (nat_add (nat_add A (nat_sign x)) I)
                         (nat_add A (nat_add (nat_sign x) I))
                         (nat_add_assoc A (nat_sign x) I)
                = nat_add (nat_add (nat_sign x) A) I
                    by ap (y ↦ nat_add y I) (nat_add_comm A (nat_sign x)) ∎)
    = nat_add (nat_add (nat_add (S zero.) A) I) L
        by ap (y ↦ nat_add (nat_add (nat_add y A) I) L)
             (inv Nat (S zero.) (nat_sign x) (landing_from_valid m a v t)) ∎

def ahead_pos (m : Nat) (a : Siteswap m) (v : Valid m a) (t h : Nat)
  : Le 1 (ahead m a t (suc. h))
  ≔
  let A ≔ nat_sum h (e ↦ state m a t (suc. e)) in
  let le_aux
    : (x s : Nat) → Id Nat s (nat_sign x)
      → Le 1 (nat_add (nat_add s A) (nat_lt_ind x (suc. h)))
    ≔ x s p ↦ match x [
  | zero. ↦ ()
  | suc. _ ↦
      le_add_right 1 (nat_add s A) (nat_lt_ind x (suc. h))
        (le_from_id_upper 1 (nat_add 1 A) (nat_add s A)
           (ap (y ↦ nat_add y A) (inv Nat s 1 p))
           (le_from_id_upper 1 (suc. (nat_add zero. A)) (nat_add 1 A)
              (inv Nat (nat_add 1 A) (suc. (nat_add zero. A))
                 (nat_add_suc_left zero. A)) ()))] in
  le_aux (throw m a t) (state m a t zero.) (landing_from_valid m a v t)

{` Encoding after decoding. `}
def ahead_of_flight (m : Nat) (c : Fin (suc. m) → Nat) (a : Siteswap m)
  (v : Valid m a) (fl : (r : Fin (suc. m)) → Flight m c r (c r) (a r))
  (h t k : Nat) (f : Flight m c (zmod_of_nat m t) k h)
  : Id Nat (ahead m a t h) k
  ≔ match h [
| zero. ↦ match k [
  | zero. ↦ ahead_zero m a t
  | suc. _ ↦ match no_suc_eq_zero zero. f [ ]]
| suc. h ↦ match k [
  | zero. ↦ match no_zero_eq_suc h f [ ]
  | suc. j ↦
      let r1 ≔ zmod_of_nat m (suc. t) in
      let c1 ≔ c r1 in
      let f1 ≔ flight_pred m c (zmod_of_nat m t) j h f in
      let ih ≔ ahead_of_flight m c a v fl h (suc. t) (next_rank c1 j) f1 in
      let rc ≔ ahead_succ m a v t h in
      match le_dec (suc. j) c1 [
      | inl. lt ↦
          let e1 ≔ next_rank_lt c1 j lt in
          let hl
            ≔ flight_lt m c r1 (next_rank c1 j) c1 h (a r1) f1 (fl r1)
                (le_from_id (suc. j) (suc. (next_rank c1 j)) c1
                   (ap (y ↦ suc. y) (inv Nat (next_rank c1 j) j e1)) lt) in
          let z
            ≔ nat_lt_ind_from_le (a r1) h
                (le_trans h (suc. h) (a r1) (le_suc h) hl) in
          calc
            ahead m a t (suc. h)
            = nat_add (ahead m a t (suc. h)) (nat_lt_ind (a r1) h)
                by ap (nat_add (ahead m a t (suc. h)))
                     (inv Nat (nat_lt_ind (a r1) h) zero. z)
            = suc. (ahead m a (suc. t) h)
                by inv Nat (suc. (ahead m a (suc. t) h))
                     (nat_add (ahead m a t (suc. h)) (nat_lt_ind (a r1) h))
                     rc
            = suc. (next_rank c1 j)
                by ap (y ↦ suc. y) ih
            = suc. j
                by ap (y ↦ suc. y) e1 ∎
      | inr. nlt ↦
          let e1 ≔ next_rank_ge c1 j (lt_from_not_le (suc. j) c1 nlt) in
          let hl
            ≔ flight_lt m c r1 c1 (next_rank c1 j) (a r1) h (fl r1) f1
                (le_from_id_upper (suc. c1) (suc. j) (next_rank c1 j)
                   (inv Nat (next_rank c1 j) (suc. j) e1)
                   (lt_from_not_le (suc. j) c1 nlt)) in
          let o ≔ nat_lt_ind_from_lt (a r1) h hl in
          suc_injective (ahead m a t (suc. h)) (suc. j)
            (calc
               (suc. (ahead m a t (suc. h)) : Nat)
               = nat_add (ahead m a t (suc. h)) (nat_lt_ind (a r1) h)
                   by ap (nat_add (ahead m a t (suc. h)))
                        (inv Nat (nat_lt_ind (a r1) h) 1 o)
               = suc. (ahead m a (suc. t) h)
                   by inv Nat (suc. (ahead m a (suc. t) h))
                        (nat_add (ahead m a t (suc. h))
                           (nat_lt_ind (a r1) h)) rc
               = suc. (next_rank c1 j)
                   by ap (y ↦ suc. y) ih
               = suc. (suc. j)
                   by ap (y ↦ suc. y) e1 ∎)]]]

def cards_of_flights (m : Nat) (c : Fin (suc. m) → Nat) (a : Siteswap m)
  (v : Valid m a) (fl : (r : Fin (suc. m)) → Flight m c r (c r) (a r))
  (r : Fin (suc. m))
  : Id Nat (cards m a r) (c r)
  ≔
  let t ≔ fin_val (suc. m) r in
  calc
    cards m a r
    = ahead m a t (throw m a t)
        by inv Nat (ahead m a t (throw m a t)) (card m a t)
             (card_ahead m a t)
    = c (zmod_of_nat m t)
        by ahead_of_flight m c a v fl (throw m a t) t (c (zmod_of_nat m t))
             (fl (zmod_of_nat m t))
    = c r
        by ap c (zmod_section m r) ∎

def cards_of_siteswap_of_cards (m : Nat) (c : Fin (suc. m) → Nat)
  (r : Fin (suc. m))
  : Id Nat (cards m (siteswap_of_cards m c) r) (c r)
  ≔ cards_of_flights m c (siteswap_of_cards m c) (valid_of_cards m c)
      (flight_of_cards m c) r

{` Decoding after encoding. `}
def ahead_throw_lt (m : Nat) (a : Siteswap m) (t y : Nat)
  (lt : Le (suc. (throw m a t)) y)
  : Le (suc. (card m a t)) (ahead m a t y)
  ≔ le_from_id_upper (suc. (card m a t))
      (nat_add (nat_sum y (state m a t)) 1) (ahead m a t y)
      (ap (nat_add (nat_sum y (state m a t)))
         (inv Nat (nat_lt_ind (throw m a t) y) 1
            (nat_lt_ind_from_lt (throw m a t) y lt)))
      (nat_sum_mono (throw m a t) y (state m a t)
         (le_trans (throw m a t) (suc. (throw m a t)) y
            (le_suc (throw m a t)) lt))

def ahead_lt_card (m : Nat) (a : Siteswap m) (t h : Nat)
  (occ : Le 1 (state m a t h)) (lt : Le (suc. h) (throw m a t))
  : Le (suc. (ahead m a t h)) (card m a t)
  ≔
  let S ≔ state m a t in
  le_from_id (suc. (nat_sum h S)) (suc. (ahead m a t h)) (card m a t)
    (ap (y ↦ suc. y)
       (ap (nat_add (nat_sum h S))
          (inv Nat (nat_lt_ind (throw m a t) h) zero.
             (nat_lt_ind_from_le (throw m a t) h
                (le_trans h (suc. h) (throw m a t) (le_suc h) lt)))))
    (le_trans (suc. (nat_sum h S)) (nat_sum (suc. h) S) (card m a t)
       (le_from_id_upper (suc. (nat_sum h S)) (nat_add (nat_sum h S) (S h))
          (nat_sum (suc. h) S)
          (inv Nat (nat_sum (suc. h) S) (nat_add (nat_sum h S) (S h))
             (nat_sum_snoc h S))
          (add_le_add_left 1 (S h) (nat_sum h S) occ))
       (nat_sum_mono (suc. h) (throw m a t) S lt))

def no_landing_at_throw (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t x : Nat) (occ : Le 1 (state m a t x)) (q : Id Nat (throw m a t) x)
  : Empty
  ≔
  let r ≔ zmod_of_nat m t in
  let w
    ≔ nat_sum_pos (window m a)
        (d ↦ nat_delta (history m a t d) (suc. (nat_add x d))) occ in
  let d ≔ w .fst in
  let p : Id Nat (a (back m r d)) (suc. (nat_add x d))
    ≔ id_from_nat_delta (history m a t d) (suc. (nat_add x d)) (w .snd) in
  let e
    ≔ injective_from_valid m a v (back m r d) r
        (calc
           landing_residue m a (back m r d)
           = zmod_iter m x r
               by landing_residue_back m a r x d p
           = zmod_iter m (a r) r
               by ap (k ↦ zmod_iter m k r) (inv Nat (a r) x q)
           = landing_residue m a r
               by inv (Fin (suc. m)) (landing_residue m a r)
                    (zmod_iter m (a r) r) (zmod_of_nat_shift m r (a r)) ∎)
    in
  no_suc_le_self x
    (le_from_id_upper (suc. x) (suc. (nat_add x d)) x
       (calc
          (suc. (nat_add x d) : Nat)
          = a (back m r d)
              by inv Nat (a (back m r d)) (suc. (nat_add x d)) p
          = a r
              by ap a e
          = x
              by q ∎) (le_add_right x x d (le_refl x)))

def flight_suc_pos (m : Nat) (c : Fin (suc. m) → Nat) (r : Fin (suc. m))
  (k h : Nat) (pos : Le 1 k)
  (f : Flight m c (zmod_succ m r)
         (next_rank (c (zmod_succ m r)) (nat_pred k)) h)
  : Flight m c r k (suc. h)
  ≔ match k [ zero. ↦ match pos [ ] | suc. j ↦ flight_suc m c r j h f ]

def flight_of_ahead (m : Nat) (a : Siteswap m) (v : Valid m a) (h t : Nat)
  (occ : Le 1 (nat_add (state m a t h) (nat_delta (throw m a t) h)))
  : Flight m (cards m a) (zmod_of_nat m t) (ahead m a t h) h
  ≔ match h [
| zero. ↦
    tr Nat (x ↦ Flight m (cards m a) (zmod_of_nat m t) x zero.) zero.
      (ahead m a t zero.)
      (inv Nat (ahead m a t zero.) zero. (ahead_zero m a t))
      (flight_zero m (cards m a) (zmod_of_nat m t))
| suc. h ↦
    let c ≔ cards m a in
    let r1 ≔ zmod_of_nat m (suc. t) in
    let A ≔ ahead m a t (suc. h) in
    let pos ≔ ahead_pos m a v t h in
    let y ≔ throw m a (suc. t) in
    let occ1 : Le 1 (state m a (suc. t) h)
      ≔ le_from_id_upper 1
          (nat_add (state m a t (suc. h))
             (nat_delta (throw m a t) (suc. h))) (state m a (suc. t) h)
          (inv Nat (state m a (suc. t) h)
             (nat_add (state m a t (suc. h))
                (nat_delta (throw m a t) (suc. h))) (state_succ m a t h))
          occ in
    let ih
      ≔ flight_of_ahead m a v h (suc. t)
          (le_add_right 1 (state m a (suc. t) h) (nat_delta y h) occ1) in
    let rc ≔ ahead_succ m a v t h in
    let cz ≔ card_zmod m a (suc. t) in
    let e : Id Nat (ahead m a (suc. t) h) (next_rank (c r1) (nat_pred A))
      ≔ match le_dec (suc. y) h [
    | inl. lt ↦
        let eA : Id Nat (ahead m a (suc. t) h) A
          ≔ suc_injective (ahead m a (suc. t) h) A
              (cat Nat (suc. (ahead m a (suc. t) h))
                 (nat_add A (nat_lt_ind y h)) (suc. A) rc
                 (ap (nat_add A) (nat_lt_ind_from_lt y h lt))) in
        let le1 : Le (suc. (c r1)) A
          ≔ le_from_id (suc. (card m a (suc. t))) (suc. (c r1)) A
              (ap (z ↦ suc. z) (inv Nat (c r1) (card m a (suc. t)) cz))
              (le_from_id_upper (suc. (card m a (suc. t)))
                 (ahead m a (suc. t) h) A eA
                 (ahead_throw_lt m a (suc. t) h lt)) in
        calc
          ahead m a (suc. t) h
          = A
              by eA
          = suc. (nat_pred A)
              by inv Nat (suc. (nat_pred A)) A (suc_pred A pos)
          = next_rank (c r1) (nat_pred A)
              by inv Nat (next_rank (c r1) (nat_pred A))
                   (suc. (nat_pred A))
                   (next_rank_ge (c r1) (nat_pred A) (le_pred (c r1) A le1)) ∎
    | inr. nlt ↦
        let eP : Id Nat (ahead m a (suc. t) h) (nat_pred A)
          ≔ ap nat_pred
              (cat Nat (suc. (ahead m a (suc. t) h))
                 (nat_add A (nat_lt_ind y h)) A rc
                 (ap (nat_add A)
                    (nat_lt_ind_from_le y h (lt_from_not_le (suc. y) h nlt))))
          in
        let lt : Le (suc. h) y ≔ match le_dec (suc. h) y [
        | inl. lt ↦ lt
        | inr. nlt' ↦
          match
            no_landing_at_throw m a v (suc. t) h occ1
              (le_antisym y h (lt_from_not_le (suc. h) y nlt')
                 (lt_from_not_le (suc. y) h nlt)) [ ]] in
        let le1 : Le (suc. (nat_pred A)) (c r1)
          ≔ le_from_id (suc. (ahead m a (suc. t) h)) (suc. (nat_pred A))
              (c r1) (ap (z ↦ suc. z) eP)
              (le_from_id_upper (suc. (ahead m a (suc. t) h))
                 (card m a (suc. t)) (c r1)
                 (inv Nat (c r1) (card m a (suc. t)) cz)
                 (ahead_lt_card m a (suc. t) h occ1 lt)) in
        cat Nat (ahead m a (suc. t) h) (nat_pred A)
          (next_rank (c r1) (nat_pred A)) eP
          (inv Nat (next_rank (c r1) (nat_pred A)) (nat_pred A)
             (next_rank_lt (c r1) (nat_pred A) le1))] in
    flight_suc_pos m c (zmod_of_nat m t) A h pos
      (tr Nat (x ↦ Flight m c r1 x h) (ahead m a (suc. t) h)
         (next_rank (c r1) (nat_pred A)) e ih)]

def siteswap_of_cards_of_siteswap (m : Nat) (a : Siteswap m)
  (v : Valid m a) (r : Fin (suc. m))
  : Id Nat (siteswap_of_cards m (cards m a) r) (a r)
  ≔
  let t ≔ fin_val (suc. m) r in
  let x ≔ throw m a t in
  let f0
    ≔ flight_of_ahead m a v x t
        (le_from_id_upper 1 (nat_add (state m a t x) 1)
           (nat_add (state m a t x) (nat_delta x x))
           (ap (nat_add (state m a t x))
              (inv Nat (nat_delta x x) 1 (nat_delta_self x))) ()) in
  let f1 : Flight m (cards m a) (zmod_of_nat m t) (cards m a r) x
    ≔ tr Nat (k ↦ Flight m (cards m a) (zmod_of_nat m t) k x)
        (ahead m a t x) (cards m a r) (card_ahead m a t) f0 in
  let f2 : Flight m (cards m a) r (cards m a r) (a r)
    ≔ tr (Fin (suc. m)) (s ↦ Flight m (cards m a) s (cards m a r) (a s))
        (zmod_of_nat m t) r (zmod_section m r) f1 in
  flight_unique m (cards m a) r (cards m a r)
    (siteswap_of_cards m (cards m a) r) (a r)
    (flight_of_cards m (cards m a) r) f2

{` The correspondence with vectors of cards. `}
def balls_of_cards_le (m : Nat) (c : Fin (suc. m) → Nat) (b : Nat)
  (hc : (r : Fin (suc. m)) → Le (c r) b)
  : Le (balls m (siteswap_of_cards m c) zero.) b
  ≔
  let a ≔ siteswap_of_cards m c in
  let w ≔ balls_largest_card m a (valid_of_cards m c) .snd in
  le_from_id (c (w .fst)) (balls m a zero.) b
    (cat Nat (c (w .fst)) (cards m a (w .fst)) (balls m a zero.)
       (inv Nat (cards m a (w .fst)) (c (w .fst))
          (cards_of_siteswap_of_cards m c (w .fst))) (w .snd))
    (hc (w .fst))

def ValidLe (m b : Nat) : Type
  ≔ Pair (Siteswap m) (a ↦ Prod (Valid m a) (Le (balls m a zero.) b))

def valid_le_prop (m b : Nat) (a : Siteswap m)
  : IsProp (Prod (Valid m a) (Le (balls m a zero.) b))
  ≔ prod_is_prop (Valid m a) (Le (balls m a zero.) b) (valid_is_prop m a)
      (le_is_prop (balls m a zero.) b)

def cards_le (m b : Nat) (v : ValidLe m b) (r : Fin (suc. m))
  : Fin (suc. b)
  ≔ zmod_of_nat b (cards m (v .fst) r)

def valid_of_cards_le (m b : Nat) (c : Fin (suc. m) → Fin (suc. b))
  : ValidLe m b
  ≔ (
  siteswap_of_cards m (r ↦ fin_val (suc. b) (c r)),
  (valid_of_cards m (r ↦ fin_val (suc. b) (c r)),
   balls_of_cards_le m (r ↦ fin_val (suc. b) (c r)) b
     (r ↦ fin_val_le b (c r))))

def cards_le_of_cards (m b : Nat) (c : Fin (suc. m) → Fin (suc. b))
  : Id (Fin (suc. m) → Fin (suc. b))
      (cards_le m b (valid_of_cards_le m b c)) c
  ≔ funext (Fin (suc. m)) (Fin (suc. b))
      (cards_le m b (valid_of_cards_le m b c)) c
      (r ↦
       cat (Fin (suc. b))
         (zmod_of_nat b
            (cards m (siteswap_of_cards m (s ↦ fin_val (suc. b) (c s))) r))
         (zmod_of_nat b (fin_val (suc. b) (c r))) (c r)
         (ap (zmod_of_nat b)
            (cards_of_siteswap_of_cards m (s ↦ fin_val (suc. b) (c s)) r))
         (zmod_section b (c r)))

def card_le_bound (m b : Nat) (v : ValidLe m b) (r : Fin (suc. m))
  : Le (cards m (v .fst) r) b
  ≔ le_trans (cards m (v .fst) r) (balls m (v .fst) zero.) b
      (balls_largest_card m (v .fst) (v .snd .fst) .fst r) (v .snd .snd)

def valid_of_cards_le_of_valid (m b : Nat) (v : ValidLe m b)
  : Id (ValidLe m b) (valid_of_cards_le m b (cards_le m b v)) v
  ≔
  let a ≔ v .fst in
  let c' : Fin (suc. m) → Nat
    ≔ s ↦ fin_val (suc. b) (zmod_of_nat b (cards m a s)) in
  pair_id_from_fst (Siteswap m)
    (x ↦ Prod (Valid m x) (Le (balls m x zero.) b)) (valid_le_prop m b)
    (valid_of_cards_le m b (cards_le m b v)) v
    (cat (Siteswap m) (siteswap_of_cards m c')
       (siteswap_of_cards m (cards m a)) a
       (ap (siteswap_of_cards m)
          (funext (Fin (suc. m)) Nat c' (cards m a)
             (s ↦ zmod_of_nat_val b (cards m a s) (card_le_bound m b v s))))
       (funext (Fin (suc. m)) Nat (siteswap_of_cards m (cards m a)) a
          (siteswap_of_cards_of_siteswap m a (v .snd .fst))))

def cards_equiv (m b : Nat) (c : Fin (suc. m) → Fin (suc. b))
  : Contr
      (Fibre (ValidLe m b) (Fin (suc. m) → Fin (suc. b)) (cards_le m b) c)
  ≔ contr_fibre_from_inverse (ValidLe m b) (Fin (suc. m) → Fin (suc. b))
      (fun_is_set (Fin (suc. m)) (Fin (suc. b)) (fin_is_set (suc. b)))
      (cards_le m b) (valid_of_cards_le m b)
      (valid_of_cards_le_of_valid m b) (cards_le_of_cards m b) c

def cards_le_bijective (m b : Nat)
  : Bijective (ValidLe m b) (Fin (suc. m) → Fin (suc. b)) (cards_le m b)
  ≔ bijective_from_inverse (ValidLe m b) (Fin (suc. m) → Fin (suc. b))
      (cards_le m b) (valid_of_cards_le m b)
      (valid_of_cards_le_of_valid m b) (cards_le_of_cards m b)

{` The count. `}
def count_le (m b : Nat) : Card (ValidLe m b) (npow (suc. b) (suc. m))
  ≔ card_bij (ValidLe m b) (Fin (suc. m) → Fin (suc. b))
      (npow (suc. b) (suc. m)) (cards_le m b) (cards_le_bijective m b)
      (card_pow (Fin (suc. b)) (suc. b) (suc. m) (card_fin (suc. b)))

def ValidEq (m b : Nat) : Type
  ≔ Pair (Siteswap m) (a ↦ Prod (Valid m a) (Id Nat (balls m a zero.) b))

def ValidLt (m b : Nat) : Type
  ≔ Pair (Siteswap m)
      (a ↦ Prod (Valid m a) (Le (suc. (balls m a zero.)) b))

def valid_eq_prop (m b : Nat) (a : Siteswap m)
  : IsProp (Prod (Valid m a) (Id Nat (balls m a zero.) b))
  ≔ prod_is_prop (Valid m a) (Id Nat (balls m a zero.) b)
      (valid_is_prop m a) (nat_is_set (balls m a zero.) b)

def valid_lt_prop (m b : Nat) (a : Siteswap m)
  : IsProp (Prod (Valid m a) (Le (suc. (balls m a zero.)) b))
  ≔ prod_is_prop (Valid m a) (Le (suc. (balls m a zero.)) b)
      (valid_is_prop m a) (le_is_prop (suc. (balls m a zero.)) b)

def valid_join (m b : Nat) (s : Sum (ValidEq m b) (ValidLt m b))
  : ValidLe m b
  ≔ match s [
| inl. e ↦ (
    e .fst,
    (e .snd .fst,
     le_from_id_upper (balls m (e .fst) zero.) (balls m (e .fst) zero.) b
       (e .snd .snd) (le_refl (balls m (e .fst) zero.))))
| inr. l ↦ (
    l .fst,
    (l .snd .fst,
     le_trans (balls m (l .fst) zero.) (suc. (balls m (l .fst) zero.)) b
       (le_suc (balls m (l .fst) zero.)) (l .snd .snd)))]

def valid_split_dec (m b : Nat) (a : Siteswap m) (va : Valid m a)
  (hb : Le (balls m a zero.) b)
  (d : Sum (Le (suc. (balls m a zero.)) b)
         (Not (Le (suc. (balls m a zero.)) b)))
  : Sum (ValidEq m b) (ValidLt m b)
  ≔ match d [
| inl. lt ↦ inr. (a, (va, lt))
| inr. nlt ↦
    inl.
      (a,
       (va,
        le_antisym (balls m a zero.) b hb
          (lt_from_not_le (suc. (balls m a zero.)) b nlt)))]

def valid_split (m b : Nat) (v : ValidLe m b)
  : Sum (ValidEq m b) (ValidLt m b)
  ≔ valid_split_dec m b (v .fst) (v .snd .fst) (v .snd .snd)
      (le_dec (suc. (balls m (v .fst) zero.)) b)

def valid_join_split (m b : Nat) (a : Siteswap m) (va : Valid m a)
  (hb : Le (balls m a zero.) b)
  (d : Sum (Le (suc. (balls m a zero.)) b)
         (Not (Le (suc. (balls m a zero.)) b)))
  : Id (ValidLe m b) (valid_join m b (valid_split_dec m b a va hb d))
      (a, (va, hb))
  ≔ match d [
| inl. lt ↦
    pair_id_from_fst (Siteswap m)
      (x ↦ Prod (Valid m x) (Le (balls m x zero.) b)) (valid_le_prop m b)
      (valid_join m b (inr. (a, (va, lt)))) (a, (va, hb)) (refl a)
| inr. nlt ↦
    pair_id_from_fst (Siteswap m)
      (x ↦ Prod (Valid m x) (Le (balls m x zero.) b)) (valid_le_prop m b)
      (valid_join m b
         (inl.
            (a,
             (va,
              le_antisym (balls m a zero.) b hb
                (lt_from_not_le (suc. (balls m a zero.)) b nlt)))))
      (a, (va, hb)) (refl a)]

def valid_split_join_eq (m b : Nat) (a : Siteswap m) (va : Valid m a)
  (e : Id Nat (balls m a zero.) b) (hb : Le (balls m a zero.) b)
  (d : Sum (Le (suc. (balls m a zero.)) b)
         (Not (Le (suc. (balls m a zero.)) b)))
  : Id (Sum (ValidEq m b) (ValidLt m b)) (valid_split_dec m b a va hb d)
      (inl. (a, (va, e)))
  ≔ match d [
| inl. lt ↦
  match
    no_suc_le_self b
      (le_from_id (suc. (balls m a zero.)) (suc. b) b (ap (x ↦ suc. x) e)
         lt) [ ]
| inr. nlt ↦
    inl.
      (pair_id_from_fst (Siteswap m)
         (x ↦ Prod (Valid m x) (Id Nat (balls m x zero.) b))
         (valid_eq_prop m b)
         (a,
          (va,
           le_antisym (balls m a zero.) b hb
             (lt_from_not_le (suc. (balls m a zero.)) b nlt))) (a, (va, e))
         (refl a))]

def valid_split_join_lt (m b : Nat) (a : Siteswap m) (va : Valid m a)
  (l : Le (suc. (balls m a zero.)) b) (hb : Le (balls m a zero.) b)
  (d : Sum (Le (suc. (balls m a zero.)) b)
         (Not (Le (suc. (balls m a zero.)) b)))
  : Id (Sum (ValidEq m b) (ValidLt m b)) (valid_split_dec m b a va hb d)
      (inr. (a, (va, l)))
  ≔ match d [
| inl. lt ↦
    inr.
      (pair_id_from_fst (Siteswap m)
         (x ↦ Prod (Valid m x) (Le (suc. (balls m x zero.)) b))
         (valid_lt_prop m b) (a, (va, lt)) (a, (va, l)) (refl a))
| inr. nlt ↦ match nlt l [ ]]

def valid_join_bijective (m b : Nat)
  : Bijective (Sum (ValidEq m b) (ValidLt m b)) (ValidLe m b)
      (valid_join m b)
  ≔ bijective_from_inverse (Sum (ValidEq m b) (ValidLt m b)) (ValidLe m b)
      (valid_join m b) (valid_split m b)
      (s ↦
       match s [
       | inl. e ↦
           valid_split_join_eq m b (e .fst) (e .snd .fst) (e .snd .snd)
             (le_from_id_upper (balls m (e .fst) zero.)
                (balls m (e .fst) zero.) b (e .snd .snd)
                (le_refl (balls m (e .fst) zero.)))
             (le_dec (suc. (balls m (e .fst) zero.)) b)
       | inr. l ↦
           valid_split_join_lt m b (l .fst) (l .snd .fst) (l .snd .snd)
             (le_trans (balls m (l .fst) zero.)
                (suc. (balls m (l .fst) zero.)) b
                (le_suc (balls m (l .fst) zero.)) (l .snd .snd))
             (le_dec (suc. (balls m (l .fst) zero.)) b)])
      (v ↦
       valid_join_split m b (v .fst) (v .snd .fst) (v .snd .snd)
         (le_dec (suc. (balls m (v .fst) zero.)) b))

def count_lt (m b : Nat) : Card (ValidLt m b) (npow b (suc. m)) ≔ match b [
| zero. ↦ (
    v ↦ v .snd .snd,
    bijective_from_inverse (ValidLt m zero.) Empty (v ↦ v .snd .snd)
      (e ↦ match e [ ]) (v ↦ match v .snd .snd [ ]) (e ↦ match e [ ]))
| suc. b ↦ count_le m b]

def count_eq (m b : Nat)
  : Card (ValidEq m b) (nat_sub (npow (suc. b) (suc. m)) (npow b (suc. m)))
  ≔ card_sum_cancel (ValidEq m b) (ValidLt m b) (npow (suc. b) (suc. m))
      (npow b (suc. m))
      (card_bij (Sum (ValidEq m b) (ValidLt m b)) (ValidLe m b)
         (npow (suc. b) (suc. m)) (valid_join m b)
         (valid_join_bijective m b) (count_le m b)) (count_lt m b)

{` Period one. `}
def flight_constant (c k : Nat) (h : Le k c) : Flight 0 (_ ↦ c) none. k k
  ≔ match k [
| zero. ↦ flight_zero 0 (_ ↦ c) none.
| suc. j ↦
    flight_suc 0 (_ ↦ c) none. j j
      (tr Nat (x ↦ Flight 0 (_ ↦ c) none. x j) j (next_rank c j)
         (inv Nat (next_rank c j) j (next_rank_lt c j h))
         (flight_constant c j (le_trans j (suc. j) c (le_suc j) h)))]

def siteswap_of_cards_one (c : Nat)
  : Id Nat (siteswap_of_cards 0 (_ ↦ c) none.) c
  ≔ flight_unique 0 (_ ↦ c) none. c (siteswap_of_cards 0 (_ ↦ c) none.) c
      (flight_of_cards 0 (_ ↦ c) none.) (flight_constant c c (le_refl c))

def cards_one (c : Nat) : Id Nat (cards 0 (ss1 c) none.) c
  ≔ cat Nat (cards 0 (ss1 c) none.)
      (cards 0 (siteswap_of_cards 0 (_ ↦ c)) none.) c
      (ap (x ↦ cards 0 x none.)
         (funext (Fin 1) Nat (ss1 c) (siteswap_of_cards 0 (_ ↦ c))
            (r ↦
             match r [
             | none. ↦
                 inv Nat (siteswap_of_cards 0 (_ ↦ c) none.) c
                   (siteswap_of_cards_one c)
             | some. e ↦ match e [ ]])))
      (cards_of_siteswap_of_cards 0 (_ ↦ c) none.)

{` Examples. `}
def cards_examples
  : Prod
      (Id (List Nat) (tabulate 3 (card 2 (ss3 5 3 1)))
         (cons. 3 (cons. 2 (cons. 1 nil.))))
      (Prod
         (Id (List Nat) (tabulate 3 (card 2 (ss3 4 4 1)))
            (cons. 3 (cons. 3 (cons. 1 nil.))))
         (Prod
            (Id (List Nat) (tabulate 3 (card 2 (ss3 0 0 0)))
               (cons. 0 (cons. 0 (cons. 0 nil.))))
            (Id (List Nat) (tabulate 2 (card 1 (ss2 0 2)))
               (cons. 0 (cons. 1 nil.)))))
  ≔ (refl _, (refl _, (refl _, refl _)))

def decode_examples
  : Prod
      (Id (List Nat)
         (tabulate 3 (throw 2 (siteswap_of_cards 2 (ss3 3 2 1))))
         (cons. 5 (cons. 3 (cons. 1 nil.))))
      (Id (List Nat)
         (tabulate 3 (throw 2 (siteswap_of_cards 2 (ss3 3 3 1))))
         (cons. 4 (cons. 4 (cons. 1 nil.))))
  ≔ (refl _, refl _)

def period_two_two
  : Id (List (List Nat))
      (cons. (tabulate 2 (throw 1 (siteswap_of_cards 1 (ss2 0 0))))
         (cons. (tabulate 2 (throw 1 (siteswap_of_cards 1 (ss2 0 1))))
            (cons. (tabulate 2 (throw 1 (siteswap_of_cards 1 (ss2 0 2))))
               (cons.
                  (tabulate 2 (throw 1 (siteswap_of_cards 1 (ss2 1 0))))
                  (cons.
                     (tabulate 2 (throw 1 (siteswap_of_cards 1 (ss2 1 1))))
                     (cons.
                        (tabulate 2
                           (throw 1 (siteswap_of_cards 1 (ss2 1 2))))
                        (cons.
                           (tabulate 2
                              (throw 1 (siteswap_of_cards 1 (ss2 2 0))))
                           (cons.
                              (tabulate 2
                                 (throw 1 (siteswap_of_cards 1 (ss2 2 1))))
                              (cons.
                                 (tabulate 2
                                    (throw 1
                                       (siteswap_of_cards 1 (ss2 2 2))))
                                 nil.)))))))))
      (cons. (cons. 0 (cons. 0 nil.))
         (cons. (cons. 0 (cons. 2 nil.))
            (cons. (cons. 0 (cons. 4 nil.))
               (cons. (cons. 2 (cons. 0 nil.))
                  (cons. (cons. 1 (cons. 1 nil.))
                     (cons. (cons. 1 (cons. 3 nil.))
                        (cons. (cons. 4 (cons. 0 nil.))
                           (cons. (cons. 3 (cons. 1 nil.))
                              (cons. (cons. 2 (cons. 2 nil.)) nil.)))))))))
  ≔ refl _

def counts
  : Prod (Card (ValidEq 1 1) 3)
      (Prod (Card (ValidEq 2 2) 19)
         (Prod (Card (ValidEq 3 2) 65)
            (Prod (Card (ValidLe 2 3) 64) (Card (ValidEq 2 3) 37))))
  ≔ (
  count_eq 1 1,
  (count_eq 2 2, (count_eq 3 2, (count_le 2 3, count_eq 2 3))))

{` Counting by enumeration. `}
def sum_compositions (k s : Nat) (P : (Fin k → Nat) → Nat) : Nat
  ≔ match k [
| zero. ↦ match s [ zero. ↦ P (e ↦ absurd Nat e) | suc. _ ↦ zero. ]
| suc. k ↦
    nat_sum (suc. s)
      (x ↦
       sum_compositions k (nat_sub s x)
         (f ↦ P (o ↦ match o [ none. ↦ x | some. i ↦ f i ])))]

def exactly_ind (m b : Nat) (a : Siteswap m) (d : Dec (Valid m a)) : Nat
  ≔ match d [ inl. _ ↦ nat_delta (balls m a zero.) b | inr. _ ↦ zero. ]

def count_by_enumeration (m b : Nat) : Nat
  ≔ sum_compositions (suc. m) (nat_mul (suc. m) b)
      (a ↦ exactly_ind m b a (valid_dec m a))

def counts_by_enumeration
  : Prod (Id Nat (count_by_enumeration 1 1) 3)
      (Prod (Id Nat (count_by_enumeration 2 2) 19)
         (Id Nat (count_by_enumeration 3 2) 65))
  ≔ (refl _, (refl _, refl _))
