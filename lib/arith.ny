{` More arithmetic on natural numbers: rearranging sums, truncated
subtraction, multiplication and further order lemmas. `}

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
