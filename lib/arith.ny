{` More arithmetic on natural numbers: rearranging sums, truncated
subtraction, multiplication, powers, further order lemmas, the Kronecker
delta, the sign and the indicator of the order. `}

import "prelude"
import "id"
import "nat"
import "hlevel"

{` Rearranging sums. `}
def nat_add_right_comm (a b c : Nat)
  : Id Nat (nat_add (nat_add a b) c) (nat_add (nat_add a c) b)
  ≔ calc
  nat_add (nat_add a b) c
  = nat_add a (nat_add b c)
      by nat_add_assoc a b c
  = nat_add a (nat_add c b)
      by ap (nat_add a) (nat_add_comm b c)
  = nat_add (nat_add a c) b
      by ← nat_add_assoc a c b ∎

def nat_add_interchange (a b c d : Nat)
  : Id Nat (nat_add (nat_add a b) (nat_add c d))
      (nat_add (nat_add a c) (nat_add b d))
  ≔ calc
  nat_add (nat_add a b) (nat_add c d)
  = nat_add (nat_add (nat_add a b) c) d
      by ← nat_add_assoc (nat_add a b) c d
  = nat_add (nat_add (nat_add a c) b) d
      by ap (x ↦ nat_add x d) (nat_add_right_comm a b c)
  = nat_add (nat_add a c) (nat_add b d)
      by nat_add_assoc (nat_add a c) b d ∎

def nat_add_left_comm (a b c : Nat)
  : Id Nat (nat_add a (nat_add b c)) (nat_add b (nat_add a c))
  ≔ calc
  nat_add a (nat_add b c)
  = nat_add (nat_add a b) c
      by ← nat_add_assoc a b c
  = nat_add (nat_add b a) c
      by ap (x ↦ nat_add x c) (nat_add_comm a b)
  = nat_add b (nat_add a c)
      by nat_add_assoc b a c ∎

{` Truncated subtraction: nat_sub m n is m - n when n is at most m. `}
def nat_sub (m n : Nat) : Nat ≔ match n [
| zero. ↦ m
| suc. n ↦ match m [ zero. ↦ zero. | suc. m ↦ nat_sub m n ]]

def sub_add_from_le (m n : Nat) (h : Le n m)
  : Id Nat (nat_add (nat_sub m n) n) m
  ≔ match n [
| zero. ↦ refl m
| suc. n ↦ match m [
  | zero. ↦ match h [ ]
  | suc. m ↦ suc. (sub_add_from_le m n h)]]

def sub_suc_from_le (m n : Nat) (h : Le n m)
  : Id Nat (nat_sub (suc. m) n) (suc. (nat_sub m n))
  ≔ match n [
| zero. ↦ refl (suc. m)
| suc. n ↦ match m [ zero. ↦ match h [ ] | suc. m ↦ sub_suc_from_le m n h ]]

def le_add_right (m n e : Nat) (h : Le m n) : Le m (nat_add n e)
  ≔ match e [
| zero. ↦ h
| suc. e ↦
    le_trans m (nat_add n e) (suc. (nat_add n e)) (le_add_right m n e h)
      (le_suc (nat_add n e))]

def sub_add_comm_from_le (m n e : Nat) (h : Le n m)
  : Id Nat (nat_sub (nat_add m e) n) (nat_add (nat_sub m n) e)
  ≔ match e [
| zero. ↦ refl (nat_sub m n)
| suc. e ↦
    cat Nat (nat_sub (suc. (nat_add m e)) n)
      (suc. (nat_sub (nat_add m e) n)) (suc. (nat_add (nat_sub m n) e))
      (sub_suc_from_le (nat_add m e) n (le_add_right n m e h))
      (suc. (sub_add_comm_from_le m n e h))]

{` Le along an identification of its upper bound. `}
def le_from_id_upper (m n n' : Nat) (p : Id Nat n n') (h : Le m n)
  : Le m n'
  ≔ tr Nat (k ↦ Le m k) n n' p h

{` Multiplication, recursing on its second argument. `}
def nat_mul (m n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ nat_add (nat_mul m n) m]

def nat_mul_zero_left (n : Nat) : Id Nat (nat_mul zero. n) zero.
  ≔ match n [ zero. ↦ refl zero. | suc. n ↦ nat_mul_zero_left n ]

def nat_mul_one_left (n : Nat) : Id Nat (nat_mul 1 n) n ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦ suc. (nat_mul_one_left n)]

def nat_mul_add_right (a b c : Nat)
  : Id Nat (nat_mul (nat_add a b) c) (nat_add (nat_mul a c) (nat_mul b c))
  ≔ match c [
| zero. ↦ refl zero.
| suc. c ↦ calc
    nat_add (nat_mul (nat_add a b) c) (nat_add a b)
    = nat_add (nat_add (nat_mul a c) (nat_mul b c)) (nat_add a b)
        by ap (x ↦ nat_add x (nat_add a b)) (nat_mul_add_right a b c)
    = nat_add (nat_add (nat_mul a c) a) (nat_add (nat_mul b c) b)
        by nat_add_interchange (nat_mul a c) (nat_mul b c) a b ∎]

{` Multiplication distributes over addition on both sides, and is
commutative and associative. `}
def nat_mul_add_left (a b c : Nat)
  : Id Nat (nat_mul a (nat_add b c)) (nat_add (nat_mul a b) (nat_mul a c))
  ≔ match c [
| zero. ↦ refl (nat_mul a b)
| suc. c ↦
    cat Nat (nat_add (nat_mul a (nat_add b c)) a)
      (nat_add (nat_add (nat_mul a b) (nat_mul a c)) a)
      (nat_add (nat_mul a b) (nat_add (nat_mul a c) a))
      (ap (x ↦ nat_add x a) (nat_mul_add_left a b c))
      (nat_add_assoc (nat_mul a b) (nat_mul a c) a)]

def nat_mul_suc_left (a b : Nat)
  : Id Nat (nat_mul (suc. a) b) (nat_add (nat_mul a b) b)
  ≔ match b [
| zero. ↦ refl zero.
| suc. b ↦
    suc.
      (cat Nat (nat_add (nat_mul (suc. a) b) a)
         (nat_add (nat_add (nat_mul a b) b) a)
         (nat_add (nat_add (nat_mul a b) a) b)
         (ap (x ↦ nat_add x a) (nat_mul_suc_left a b))
         (nat_add_right_comm (nat_mul a b) b a))]

def nat_mul_comm (m n : Nat) : Id Nat (nat_mul m n) (nat_mul n m)
  ≔ match n [
| zero. ↦ inv Nat (nat_mul zero. m) zero. (nat_mul_zero_left m)
| suc. n ↦
    cat Nat (nat_add (nat_mul m n) m) (nat_add (nat_mul n m) m)
      (nat_mul (suc. n) m) (ap (x ↦ nat_add x m) (nat_mul_comm m n))
      (inv Nat (nat_mul (suc. n) m) (nat_add (nat_mul n m) m)
         (nat_mul_suc_left n m))]

def nat_mul_assoc (a b c : Nat)
  : Id Nat (nat_mul (nat_mul a b) c) (nat_mul a (nat_mul b c))
  ≔ match c [
| zero. ↦ refl zero.
| suc. c ↦
    cat Nat (nat_add (nat_mul (nat_mul a b) c) (nat_mul a b))
      (nat_add (nat_mul a (nat_mul b c)) (nat_mul a b))
      (nat_mul a (nat_add (nat_mul b c) b))
      (ap (x ↦ nat_add x (nat_mul a b)) (nat_mul_assoc a b c))
      (inv Nat (nat_mul a (nat_add (nat_mul b c) b))
         (nat_add (nat_mul a (nat_mul b c)) (nat_mul a b))
         (nat_mul_add_left a (nat_mul b c) b))]

{` Powers: npow m k is m to the power k. `}
def npow (m : Nat) (k : Nat) : Nat ≔ match k [
| zero. ↦ 1
| suc. k ↦ nat_mul (npow m k) m]

{` Le is decidable and total, addition and multiplication are monotone,
and addition cancels on the right. `}
def le_dec (m n : Nat) : Sum (Le m n) (Not (Le m n)) ≔ match m [
| zero. ↦ inl. ()
| suc. m ↦ match n [ zero. ↦ inr. (h ↦ h) | suc. n ↦ le_dec m n ]]

def lt_from_not_le (m n : Nat) (h : Not (Le m n)) : Le (suc. n) m
  ≔ match m [
| zero. ↦ absurd (Le (suc. n) zero.) (h ())
| suc. m ↦ match n [ zero. ↦ () | suc. n ↦ lt_from_not_le m n h ]]

def no_suc_le_self (n : Nat) (h : Le (suc. n) n) : Empty ≔ match n [
| zero. ↦ h
| suc. n ↦ no_suc_le_self n h]

def add_le_add_right (m n e : Nat) (h : Le m n)
  : Le (nat_add m e) (nat_add n e)
  ≔ match e [ zero. ↦ h | suc. e ↦ add_le_add_right m n e h ]

def add_le_add_left (m n e : Nat) (h : Le m n)
  : Le (nat_add e m) (nat_add e n)
  ≔ match m [
| zero. ↦ le_add_right e e n (le_refl e)
| suc. m ↦ match n [
  | zero. ↦ match h [ ]
  | suc. n ↦ add_le_add_left m n e h]]

def add_le_add (a b c d : Nat) (h : Le a b) (k : Le c d)
  : Le (nat_add a c) (nat_add b d)
  ≔ le_trans (nat_add a c) (nat_add b c) (nat_add b d)
      (add_le_add_right a b c h) (add_le_add_left c d b k)

{` A strict bound through the predecessor: if x < k then x ≤ k - 1
(le_pred) and k is (k - 1) + 1 (suc_pred). If s < t then t is s plus a
successor (lt_split). `}
def le_pred (x k : Nat) (h : Le (suc. x) k) : Le x (nat_pred k) ≔ match k [
| zero. ↦ match h [ ]
| suc. _ ↦ h]

def suc_pred (k : Nat) (h : Le 1 k) : Id Nat (suc. (nat_pred k)) k
  ≔ match k [ zero. ↦ match h [ ] | suc. k ↦ refl (suc. k) ]

def lt_split (s t : Nat) (h : Le (suc. s) t)
  : Pair Nat (d ↦ Id Nat t (nat_add s (suc. d)))
  ≔ match s, t [
| zero., zero. ↦ match h [ ]
| zero., suc. t ↦ (
    t,
    suc. (inv Nat (nat_add zero. t) t (nat_add_zero_left t)))
| suc. _, zero. ↦ match h [ ]
| suc. s, suc. t ↦
    let w ≔ lt_split s t h in
    (w .fst,
     suc.
       (cat Nat t (nat_add s (suc. (w .fst))) (nat_add (suc. s) (w .fst))
          (w .snd)
          (inv Nat (nat_add (suc. s) (w .fst)) (suc. (nat_add s (w .fst)))
             (nat_add_suc_left s (w .fst)))))]

{` A number is not itself plus a positive number. And if e + a = d + d
with a < d, then e > d: otherwise e + a < d + d. `}
def nat_neq_add_pos (a b : Nat) (h : Le 1 b) (p : Id Nat a (nat_add a b))
  : Empty
  ≔ match b [
| zero. ↦ h
| suc. b ↦
    no_suc_le_self (nat_add a b)
      (le_trans (suc. (nat_add a b)) a (nat_add a b)
         (le_from_id a (suc. (nat_add a b)) a p (le_refl a))
         (le_add_right a a b (le_refl a)))]

def lt_from_add_id_double_dec (a d e : Nat) (lt : Le (suc. a) d)
  (p : Id Nat (nat_add e a) (nat_add d d))
  (s : Sum (Le (suc. d) e) (Not (Le (suc. d) e)))
  : Le (suc. d) e
  ≔ match s [
| inl. h ↦ h
| inr. h ↦
    absurd (Le (suc. d) e)
      (no_suc_le_self (nat_add d d)
         (le_from_id (suc. (nat_add e a)) (suc. (nat_add d d))
            (nat_add d d) (suc. p)
            (add_le_add e d (suc. a) d (lt_from_not_le (suc. d) e h) lt)))]

def lt_from_add_id_double (a d e : Nat) (lt : Le (suc. a) d)
  (p : Id Nat (nat_add e a) (nat_add d d))
  : Le (suc. d) e
  ≔ lt_from_add_id_double_dec a d e lt p (le_dec (suc. d) e)

def le_from_add_le_add_right (e m n : Nat)
  (h : Le (nat_add m e) (nat_add n e))
  : Le m n
  ≔ match e [ zero. ↦ h | suc. e ↦ le_from_add_le_add_right e m n h ]

def mul_le_mul_right (a b e : Nat) (h : Le a b)
  : Le (nat_mul a e) (nat_mul b e)
  ≔ match e [
| zero. ↦ ()
| suc. e ↦
    add_le_add (nat_mul a e) (nat_mul b e) a b (mul_le_mul_right a b e h) h]

def le_mul_from_pos_right (m e : Nat) (h : Le 1 e) : Le m (nat_mul m e)
  ≔ match e [ zero. ↦ match h [ ] | suc. e ↦ le_add_left (nat_mul m e) m ]

{` Le is antisymmetric, and its proofs are unique, as nat.ny says: it is a
proposition, so it also has identifications over identifications of its
arguments. `}
def le_antisym (m n : Nat) (h : Le m n) (k : Le n m) : Id Nat m n
  ≔ match m, n [
| zero., zero. ↦ refl zero.
| zero., suc. _ ↦ match k [ ]
| suc. _, zero. ↦ match h [ ]
| suc. m, suc. n ↦ suc. (le_antisym m n h k)]

def le_is_prop (m n : Nat) : IsProp (Le m n) ≔ match m, n [
| zero., _ ↦ x y ↦ ()
| suc. _, zero. ↦ x y ↦ match x [ ]
| suc. m, suc. n ↦ le_is_prop m n]

def le_is_prop_over (m0 m1 : Nat) (m2 : Id Nat m0 m1) (n0 n1 : Nat)
  (n2 : Id Nat n0 n1) (l0 : Le m0 n0) (l1 : Le m1 n1)
  : refl Le m2 n2 l0 l1
  ≔ is_prop_over (Prod Nat Nat) (p ↦ Le (p .fst) (p .snd))
      (p ↦ le_is_prop (p .fst) (p .snd)) (m0, n0) (m1, n1) (m2, n2) l0 l1

{` Multiplication by a positive number cancels. `}
def nat_mul_cancel_left (m x y : Nat)
  (p : Id Nat (nat_mul (suc. m) x) (nat_mul (suc. m) y))
  : Id Nat x y
  ≔ match x, y [
| zero., zero. ↦ refl zero.
| zero., suc. y ↦
    absurd (Id Nat zero. (suc. y))
      (no_zero_eq_suc (nat_add (nat_mul (suc. m) y) m) p)
| suc. x, zero. ↦
    absurd (Id Nat (suc. x) zero.)
      (no_suc_eq_zero (nat_add (nat_mul (suc. m) x) m) p)
| suc. x, suc. y ↦
    suc.
      (nat_mul_cancel_left m x y
         (nat_add_cancel_right (suc. m) (nat_mul (suc. m) x)
            (nat_mul (suc. m) y) p))]

{` The Kronecker delta: nat_delta x y is 1 when x = y and 0 otherwise,
so nat_delta x x is 1 (nat_delta_self). The sign nat_sign x is 0 when x
is 0 and 1 otherwise. A number that is not positive is 0. `}
def nat_delta (x y : Nat) : Nat ≔ match x, y [
| zero., zero. ↦ 1
| zero., suc. _ ↦ zero.
| suc. _, zero. ↦ zero.
| suc. x, suc. y ↦ nat_delta x y]

def nat_sign (x : Nat) : Nat ≔ match x [ zero. ↦ zero. | suc. _ ↦ 1 ]

def nat_delta_le_one (x y : Nat) : Le (nat_delta x y) 1 ≔ match x, y [
| zero., zero. ↦ ()
| zero., suc. _ ↦ ()
| suc. _, zero. ↦ ()
| suc. x, suc. y ↦ nat_delta_le_one x y]

def id_from_nat_delta (x y : Nat) (h : Le 1 (nat_delta x y)) : Id Nat x y
  ≔ match x, y [
| zero., zero. ↦ refl zero.
| zero., suc. _ ↦ match h [ ]
| suc. _, zero. ↦ match h [ ]
| suc. x, suc. y ↦ suc. (id_from_nat_delta x y h)]

def nat_delta_from_neq (x y : Nat) (q : Not (Id Nat x y))
  : Id Nat (nat_delta x y) zero.
  ≔ match x, y [
| zero., zero. ↦ match q (refl zero.) [ ]
| zero., suc. _ ↦ refl zero.
| suc. _, zero. ↦ refl zero.
| suc. x, suc. y ↦ nat_delta_from_neq x y (p ↦ q (suc. p))]

def nat_delta_from_lt (x y : Nat) (h : Le (suc. x) y)
  : Id Nat (nat_delta x y) zero.
  ≔ match x, y [
| zero., zero. ↦ match h [ ]
| zero., suc. _ ↦ refl zero.
| suc. _, zero. ↦ refl zero.
| suc. x, suc. y ↦ nat_delta_from_lt x y h]

def nat_delta_self (x : Nat) : Id Nat (nat_delta x x) 1 ≔ match x [
| zero. ↦ refl (1 : Nat)
| suc. x ↦ nat_delta_self x]

def nat_mul_delta (x y : Nat)
  : Id Nat (nat_mul y (nat_delta x y)) (nat_mul x (nat_delta x y))
  ≔ match x, y [
| zero., zero. ↦ refl (nat_mul zero. 1)
| zero., suc. _ ↦ refl zero.
| suc. _, zero. ↦ refl zero.
| suc. x, suc. y ↦ calc
    nat_mul (suc. y) (nat_delta x y)
    = nat_add (nat_mul y (nat_delta x y)) (nat_delta x y)
        by nat_mul_suc_left y (nat_delta x y)
    = nat_add (nat_mul x (nat_delta x y)) (nat_delta x y)
        by ap (z ↦ nat_add z (nat_delta x y)) (nat_mul_delta x y)
    = nat_mul (suc. x) (nat_delta x y)
        by ← nat_mul_suc_left x (nat_delta x y) ∎]

def nat_mul_sign (x : Nat) : Id Nat (nat_mul x (nat_sign x)) x ≔ match x [
| zero. ↦ refl zero.
| suc. x ↦ nat_add_zero_left (suc. x)]

def zero_from_not_pos (x : Nat) (h : Not (Le 1 x)) : Id Nat x zero.
  ≔ match x [ zero. ↦ refl zero. | suc. _ ↦ match h () [ ] ]

{` A number at most 1 that is 0 whenever x is 0 is at most the sign of x. `}
def le_sign_from_le_one (s x : Nat) (one : Le s 1)
  (z : Id Nat x zero. → Id Nat s zero.)
  : Le s (nat_sign x)
  ≔ match x [
| zero. ↦ le_from_id zero. s zero. (inv Nat s zero. (z (refl zero.))) ()
| suc. _ ↦ one]

{` A sequence of numbers that never decreases and has period m + 1 is
constant. `}
def le_shift (g : Nat → Nat) (le : (t : Nat) → Le (g t) (g (suc. t)))
  (s k : Nat)
  : Le (g s) (g (nat_add s k))
  ≔ match k [
| zero. ↦ le_refl (g s)
| suc. k ↦
    le_trans (g s) (g (nat_add s k)) (g (suc. (nat_add s k)))
      (le_shift g le s k) (le (nat_add s k))]

def const_from_le_period (m : Nat) (g : Nat → Nat)
  (le : (t : Nat) → Le (g t) (g (suc. t)))
  (per : (t : Nat) → Id Nat (g (nat_add t (suc. m))) (g t)) (t : Nat)
  : Id Nat (g (suc. t)) (g t)
  ≔ le_antisym (g (suc. t)) (g t)
      (le_from_id_upper (g (suc. t)) (g (nat_add (suc. t) m)) (g t)
         (cat Nat (g (nat_add (suc. t) m)) (g (nat_add t (suc. m))) (g t)
            (ap g (nat_add_suc_left t m)) (per t))
         (le_shift g le (suc. t) m)) (le t)

{` The indicator of x < y: nat_lt_ind x y is 1 when x < y and 0
otherwise, so 0 when y is 0. `}
def nat_lt_ind (x y : Nat) : Nat ≔ match x, y [
| zero., zero. ↦ zero.
| zero., suc. _ ↦ 1
| suc. _, zero. ↦ zero.
| suc. x, suc. y ↦ nat_lt_ind x y]

def nat_lt_ind_from_lt (x y : Nat) (h : Le (suc. x) y)
  : Id Nat (nat_lt_ind x y) 1
  ≔ match x, y [
| zero., zero. ↦ match h [ ]
| zero., suc. _ ↦ refl (1 : Nat)
| suc. _, zero. ↦ match h [ ]
| suc. x, suc. y ↦ nat_lt_ind_from_lt x y h]

def nat_lt_ind_from_le (x y : Nat) (h : Le y x)
  : Id Nat (nat_lt_ind x y) zero.
  ≔ match x, y [
| zero., zero. ↦ refl zero.
| zero., suc. _ ↦ match h [ ]
| suc. _, zero. ↦ refl zero.
| suc. x, suc. y ↦ nat_lt_ind_from_le x y h]

def nat_lt_ind_zero (x : Nat) : Id Nat (nat_lt_ind x zero.) zero.
  ≔ match x [ zero. ↦ refl zero. | suc. _ ↦ refl zero. ]

{` The Fibonacci numbers: fib 0 = 0, fib 1 = 1, and each later one is the
sum of the two before it. `}
def fib (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ match m [ zero. ↦ 1 | suc. k ↦ nat_add (fib (suc. k)) (fib k) ]]

{` Every Fibonacci number after the first is positive, and
fib (n + 2) > n. `}
def fib_pos (n : Nat) : Le 1 (fib (suc. n)) ≔ match n [
| zero. ↦ ()
| suc. m ↦ le_add_right 1 (fib (suc. m)) (fib m) (fib_pos m)]

def fib_gt (n : Nat) : Le (suc. n) (fib (suc. (suc. n))) ≔ match n [
| zero. ↦ ()
| suc. n ↦
    add_le_add (suc. n) (fib (suc. (suc. n))) 1 (fib (suc. n)) (fib_gt n)
      (fib_pos n)]
