{` The integers. An integer is pos. n, which is n, or negsuc. n, which is
−(n + 1), so that each integer has exactly one form and equality of
integers is Id. Arithmetic goes through differences of natural numbers:
sub_nat a b is a − b, every integer is the difference of its positive
and negative parts (sub_nat_parts), and sub_nat a b = sub_nat c d as soon
as a + d = c + b (sub_nat_eq). Sums, negatives and products are defined
on the parts.

Identities between integer polynomial expressions are proved by
computation (int_eq). An expression in n integer variables becomes two
expressions in 2 n natural variables, its positive and negative parts
(tpos, tneg), and it is the difference of their values (ieval_rep). So
an integer identity follows from an identity of natural numbers, which
the solver of poly.ny decides.

Parity is a ring homomorphism to the booleans with exclusive or and and
(ipar_ieval), and the absolute value is multiplicative (abs_mul), so a
product is zero only if a factor is (int_mul_eq_zero), and 1 is the only
integer whose fifth power is 1 (fifth_root_one).

The laws of a commutative ring hold by computation (int_add_comm,
int_mul_assoc, int_mul_comm, int_mul_add and the units). The order IntLt
is a proposition (int_lt_prop), irreflexive and transitive, preserved by
adding an integer, with 0 < 1 and products of positive integers positive
(int_mul_pos); ring.ny packages these laws as the ordered commutative
ring of integers. The order is decidable (int_lt_dec), and it combines
with IntLe as expected (int_le_lt_trans, int_lt_le_trans). `}

import "prelude"
import "id"
import "hlevel"
import "nat"
import "arith"
import "fin"
import "bool"
import "poly"

def Int : Type ≔ data [ pos. (_ : Nat) | negsuc. (_ : Nat) ]

{` Differences of natural numbers. `}
def sub_nat (m n : Nat) : Int ≔ match n [
| zero. ↦ pos. m
| suc. n ↦ match m [ zero. ↦ negsuc. n | suc. m ↦ sub_nat m n ]]

def plus_part (z : Int) : Nat ≔ match z [ pos. n ↦ n | negsuc. _ ↦ zero. ]

def minus_part (z : Int) : Nat ≔ match z [
| pos. _ ↦ zero.
| negsuc. n ↦ suc. n]

def sub_nat_parts (z : Int)
  : Id Int (sub_nat (plus_part z) (minus_part z)) z
  ≔ match z [ pos. n ↦ pos. (refl n) | negsuc. n ↦ negsuc. (refl n) ]

def sub_nat_cancel (m n k : Nat)
  : Id Int (sub_nat (nat_add m k) (nat_add n k)) (sub_nat m n)
  ≔ match k [ zero. ↦ refl (sub_nat m n) | suc. k ↦ sub_nat_cancel m n k ]

def parts_sub_nat (a b : Nat)
  : Id Nat (nat_add (plus_part (sub_nat a b)) b)
      (nat_add a (minus_part (sub_nat a b)))
  ≔ match b [
| zero. ↦ refl a
| suc. b ↦ match a [
  | zero. ↦ refl (nat_add zero. (suc. b))
  | suc. a ↦
      cat Nat (suc. (nat_add (plus_part (sub_nat a b)) b))
        (suc. (nat_add a (minus_part (sub_nat a b))))
        (nat_add (suc. a) (minus_part (sub_nat a b)))
        (suc. (parts_sub_nat a b))
        (inv Nat (nat_add (suc. a) (minus_part (sub_nat a b)))
           (suc. (nat_add a (minus_part (sub_nat a b))))
           (nat_add_suc_left a (minus_part (sub_nat a b))))]]

def sub_nat_eq (a b c d : Nat) (h : Id Nat (nat_add a d) (nat_add c b))
  : Id Int (sub_nat a b) (sub_nat c d)
  ≔ calc
  sub_nat a b
  = sub_nat (nat_add a d) (nat_add b d)
      by ← sub_nat_cancel a b d
  = sub_nat (nat_add c b) (nat_add b d)
      by ap (x ↦ sub_nat x (nat_add b d)) h
  = sub_nat (nat_add c b) (nat_add d b)
      by ap (sub_nat (nat_add c b)) (nat_add_comm b d)
  = sub_nat c d
      by sub_nat_cancel c d b ∎

{` Sums, negatives, differences and products. `}
def int_add (z w : Int) : Int
  ≔ sub_nat (nat_add (plus_part z) (plus_part w))
      (nat_add (minus_part z) (minus_part w))

def int_neg (z : Int) : Int ≔ sub_nat (minus_part z) (plus_part z)

def int_sub (z w : Int) : Int ≔ int_add z (int_neg w)

def int_mul (z w : Int) : Int
  ≔ sub_nat
      (nat_add (nat_mul (plus_part z) (plus_part w))
         (nat_mul (minus_part z) (minus_part w)))
      (nat_add (nat_mul (plus_part z) (minus_part w))
         (nat_mul (minus_part z) (plus_part w)))

def add_sub_nat (a b c d : Nat)
  : Id Int (int_add (sub_nat a b) (sub_nat c d))
      (sub_nat (nat_add a c) (nat_add b d))
  ≔
  let x ≔ sub_nat a b in
  let y ≔ sub_nat c d in
  sub_nat_eq (nat_add (plus_part x) (plus_part y))
    (nat_add (minus_part x) (minus_part y)) (nat_add a c) (nat_add b d)
    (calc
       nat_add (nat_add (plus_part x) (plus_part y)) (nat_add b d)
       = nat_add (nat_add (plus_part x) b) (nat_add (plus_part y) d)
           by nat_add_interchange (plus_part x) (plus_part y) b d
       = nat_add (nat_add a (minus_part x)) (nat_add c (minus_part y))
           by refl nat_add (parts_sub_nat a b) (parts_sub_nat c d)
       = nat_add (nat_add a c) (nat_add (minus_part x) (minus_part y))
           by nat_add_interchange a (minus_part x) c (minus_part y) ∎)

def neg_sub_nat (a b : Nat) : Id Int (int_neg (sub_nat a b)) (sub_nat b a)
  ≔
  let x ≔ sub_nat a b in
  sub_nat_eq (minus_part x) (plus_part x) b a
    (calc
       nat_add (minus_part x) a
       = nat_add a (minus_part x)
           by nat_add_comm (minus_part x) a
       = nat_add (plus_part x) b
           by ← parts_sub_nat a b
       = nat_add b (plus_part x)
           by nat_add_comm (plus_part x) b ∎)

{` The variables P, Q, R, S, a, b, c, d of the identities for products. `}
def n8p : Expr 8 ≔ var. none.

def n8q : Expr 8 ≔ var. (some. none.)

def n8r : Expr 8 ≔ var. (some. (some. none.))

def n8s : Expr 8 ≔ var. (some. (some. (some. none.)))

def n8a : Expr 8 ≔ var. (some. (some. (some. (some. none.))))

def n8b : Expr 8 ≔ var. (some. (some. (some. (some. (some. none.)))))

def n8c : Expr 8
  ≔ var. (some. (some. (some. (some. (some. (some. none.))))))

def n8d : Expr 8
  ≔ var. (some. (some. (some. (some. (some. (some. (some. none.)))))))

def n8k : Expr 8
  ≔ add. (add. (mul. n8b n8r) (mul. n8a n8s))
      (add. (mul. n8a n8r) (mul. n8b n8s))

def mul_sub_nat (a b c d : Nat)
  : Id Int (int_mul (sub_nat a b) (sub_nat c d))
      (sub_nat (nat_add (nat_mul a c) (nat_mul b d))
         (nat_add (nat_mul a d) (nat_mul b c)))
  ≔
  let P ≔ plus_part (sub_nat a b) in
  let Q ≔ minus_part (sub_nat a b) in
  let R ≔ plus_part (sub_nat c d) in
  let S ≔ minus_part (sub_nat c d) in
  let hx : Id Nat (nat_add P b) (nat_add a Q) ≔ parts_sub_nat a b in
  let hy : Id Nat (nat_add R d) (nat_add c S) ≔ parts_sub_nat c d in
  let env : Env 8 ≔ (P, (Q, (R, (S, (a, (b, (c, (d, ())))))))) in
  let K
    ≔ nat_add (nat_add (nat_mul b R) (nat_mul a S))
        (nat_add (nat_mul a R) (nat_mul b S)) in
  sub_nat_eq (nat_add (nat_mul P R) (nat_mul Q S))
    (nat_add (nat_mul P S) (nat_mul Q R))
    (nat_add (nat_mul a c) (nat_mul b d))
    (nat_add (nat_mul a d) (nat_mul b c))
    (nat_add_cancel_right K
       (nat_add (nat_add (nat_mul P R) (nat_mul Q S))
          (nat_add (nat_mul a d) (nat_mul b c)))
       (nat_add (nat_add (nat_mul a c) (nat_mul b d))
          (nat_add (nat_mul P S) (nat_mul Q R)))
       (calc
          nat_add
            (nat_add (nat_add (nat_mul P R) (nat_mul Q S))
               (nat_add (nat_mul a d) (nat_mul b c))) K
          = nat_add
              (nat_add (nat_mul (nat_add P b) R) (nat_mul (nat_add a Q) S))
              (nat_add (nat_mul a (nat_add R d)) (nat_mul b (nat_add c S)))
              by poly_eq 8
                   (add.
                      (add. (add. (mul. n8p n8r) (mul. n8q n8s))
                         (add. (mul. n8a n8d) (mul. n8b n8c))) n8k)
                   (add.
                      (add. (mul. (add. n8p n8b) n8r)
                         (mul. (add. n8a n8q) n8s))
                      (add. (mul. n8a (add. n8r n8d))
                         (mul. n8b (add. n8c n8s)))) true. env
          = nat_add
              (nat_add (nat_mul (nat_add a Q) R) (nat_mul (nat_add P b) S))
              (nat_add (nat_mul a (nat_add c S)) (nat_mul b (nat_add R d)))
              by refl nat_add
                   (refl nat_add (refl nat_mul hx (refl R))
                      (refl nat_mul
                         (inv Nat (nat_add P b) (nat_add a Q) hx) (refl S)))
                   (refl nat_add (refl (nat_mul a) hy)
                      (refl (nat_mul b)
                         (inv Nat (nat_add R d) (nat_add c S) hy)))
          = nat_add
              (nat_add (nat_add (nat_mul a c) (nat_mul b d))
                 (nat_add (nat_mul P S) (nat_mul Q R))) K
              by poly_eq 8
                   (add.
                      (add. (mul. (add. n8a n8q) n8r)
                         (mul. (add. n8p n8b) n8s))
                      (add. (mul. n8a (add. n8c n8s))
                         (mul. n8b (add. n8r n8d))))
                   (add.
                      (add. (add. (mul. n8a n8c) (mul. n8b n8d))
                         (add. (mul. n8p n8s) (mul. n8q n8r))) n8k) true.
                   env ∎))

{` Integer expressions, and identities by computation. The variable
ix n k is the k-th of n + 1 variables. `}
def fin_at (n k : Nat) : Fin (suc. n) ≔ match k [
| zero. ↦ none.
| suc. k ↦ match n [ zero. ↦ none. | suc. n ↦ some. (fin_at n k) ]]

def IEnv (n : Nat) : Type ≔ match n [
| zero. ↦ Unit
| suc. n ↦ Prod Int (IEnv n)]

def ilookup (n : Nat) (env : IEnv n) (i : Fin n) : Int ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [ none. ↦ env .fst | some. i ↦ ilookup n (env .snd) i ]]

def IExpr (n : Nat) : Type ≔ data [
| ivar. (_ : Fin n)
| ilit. (_ : Int)
| iadd. (_ : IExpr n) (_ : IExpr n)
| isub. (_ : IExpr n) (_ : IExpr n)
| ineg. (_ : IExpr n)
| imul. (_ : IExpr n) (_ : IExpr n) ]

def ix (n k : Nat) : IExpr (suc. n) ≔ ivar. (fin_at n k)

def ieval (n : Nat) (env : IEnv n) (e : IExpr n) : Int ≔ match e [
| ivar. i ↦ ilookup n env i
| ilit. z ↦ z
| iadd. e f ↦ int_add (ieval n env e) (ieval n env f)
| isub. e f ↦ int_sub (ieval n env e) (ieval n env f)
| ineg. e ↦ int_neg (ieval n env e)
| imul. e f ↦ int_mul (ieval n env e) (ieval n env f)]

def double (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ suc. (suc. (double n))]

def split_env (n : Nat) (env : IEnv n) : Env (double n) ≔ match n [
| zero. ↦ ()
| suc. n ↦ (
    plus_part (env .fst),
    (minus_part (env .fst), split_env n (env .snd)))]

def pidx (n : Nat) (i : Fin n) : Fin (double n) ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [ none. ↦ none. | some. i ↦ some. (some. (pidx n i)) ]]

def midx (n : Nat) (i : Fin n) : Fin (double n) ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ some. none.
  | some. i ↦ some. (some. (midx n i))]]

def lookup_pidx (n : Nat) (env : IEnv n) (i : Fin n)
  : Id Nat (lookup (double n) (split_env n env) (pidx n i))
      (plus_part (ilookup n env i))
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ refl (plus_part (env .fst))
  | some. i ↦ lookup_pidx n (env .snd) i]]

def lookup_midx (n : Nat) (env : IEnv n) (i : Fin n)
  : Id Nat (lookup (double n) (split_env n env) (midx n i))
      (minus_part (ilookup n env i))
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ refl (minus_part (env .fst))
  | some. i ↦ lookup_midx n (env .snd) i]]

def tpos (n : Nat) (e : IExpr n) : Expr (double n) ≔ match e [
| ivar. i ↦ var. (pidx n i)
| ilit. z ↦ lit. (plus_part z)
| iadd. e f ↦ add. (tpos n e) (tpos n f)
| isub. e f ↦ add. (tpos n e) (tneg n f)
| ineg. e ↦ tneg n e
| imul. e f ↦
    add. (mul. (tpos n e) (tpos n f)) (mul. (tneg n e) (tneg n f))]

and tneg (n : Nat) (e : IExpr n) : Expr (double n) ≔ match e [
| ivar. i ↦ var. (midx n i)
| ilit. z ↦ lit. (minus_part z)
| iadd. e f ↦ add. (tneg n e) (tneg n f)
| isub. e f ↦ add. (tneg n e) (tpos n f)
| ineg. e ↦ tpos n e
| imul. e f ↦
    add. (mul. (tpos n e) (tneg n f)) (mul. (tneg n e) (tpos n f))]

def ieval_rep (n : Nat) (env : IEnv n) (e : IExpr n)
  : Id Int (ieval n env e)
      (sub_nat (eeval (double n) (split_env n env) (tpos n e))
         (eeval (double n) (split_env n env) (tneg n e)))
  ≔
  let E ≔ split_env n env in
  match e [
  | ivar. i ↦
      cat Int (ilookup n env i)
        (sub_nat (plus_part (ilookup n env i))
           (minus_part (ilookup n env i)))
        (sub_nat (lookup (double n) E (pidx n i))
           (lookup (double n) E (midx n i)))
        (inv Int
           (sub_nat (plus_part (ilookup n env i))
              (minus_part (ilookup n env i))) (ilookup n env i)
           (sub_nat_parts (ilookup n env i)))
        (refl sub_nat
           (inv Nat (lookup (double n) E (pidx n i))
              (plus_part (ilookup n env i)) (lookup_pidx n env i))
           (inv Nat (lookup (double n) E (midx n i))
              (minus_part (ilookup n env i)) (lookup_midx n env i)))
  | ilit. z ↦
      inv Int (sub_nat (plus_part z) (minus_part z)) z (sub_nat_parts z)
  | iadd. e f ↦
      cat Int (int_add (ieval n env e) (ieval n env f))
        (int_add
           (sub_nat (eeval (double n) E (tpos n e))
              (eeval (double n) E (tneg n e)))
           (sub_nat (eeval (double n) E (tpos n f))
              (eeval (double n) E (tneg n f))))
        (sub_nat
           (nat_add (eeval (double n) E (tpos n e))
              (eeval (double n) E (tpos n f)))
           (nat_add (eeval (double n) E (tneg n e))
              (eeval (double n) E (tneg n f))))
        (refl int_add (ieval_rep n env e) (ieval_rep n env f))
        (add_sub_nat (eeval (double n) E (tpos n e))
           (eeval (double n) E (tneg n e)) (eeval (double n) E (tpos n f))
           (eeval (double n) E (tneg n f)))
  | isub. e f ↦
      cat Int (int_add (ieval n env e) (int_neg (ieval n env f)))
        (int_add
           (sub_nat (eeval (double n) E (tpos n e))
              (eeval (double n) E (tneg n e)))
           (sub_nat (eeval (double n) E (tneg n f))
              (eeval (double n) E (tpos n f))))
        (sub_nat
           (nat_add (eeval (double n) E (tpos n e))
              (eeval (double n) E (tneg n f)))
           (nat_add (eeval (double n) E (tneg n e))
              (eeval (double n) E (tpos n f))))
        (refl int_add (ieval_rep n env e)
           (cat Int (int_neg (ieval n env f))
              (int_neg
                 (sub_nat (eeval (double n) E (tpos n f))
                    (eeval (double n) E (tneg n f))))
              (sub_nat (eeval (double n) E (tneg n f))
                 (eeval (double n) E (tpos n f)))
              (ap int_neg (ieval_rep n env f))
              (neg_sub_nat (eeval (double n) E (tpos n f))
                 (eeval (double n) E (tneg n f)))))
        (add_sub_nat (eeval (double n) E (tpos n e))
           (eeval (double n) E (tneg n e)) (eeval (double n) E (tneg n f))
           (eeval (double n) E (tpos n f)))
  | ineg. e ↦
      cat Int (int_neg (ieval n env e))
        (int_neg
           (sub_nat (eeval (double n) E (tpos n e))
              (eeval (double n) E (tneg n e))))
        (sub_nat (eeval (double n) E (tneg n e))
           (eeval (double n) E (tpos n e)))
        (ap int_neg (ieval_rep n env e))
        (neg_sub_nat (eeval (double n) E (tpos n e))
           (eeval (double n) E (tneg n e)))
  | imul. e f ↦
      cat Int (int_mul (ieval n env e) (ieval n env f))
        (int_mul
           (sub_nat (eeval (double n) E (tpos n e))
              (eeval (double n) E (tneg n e)))
           (sub_nat (eeval (double n) E (tpos n f))
              (eeval (double n) E (tneg n f))))
        (sub_nat
           (nat_add
              (nat_mul (eeval (double n) E (tpos n e))
                 (eeval (double n) E (tpos n f)))
              (nat_mul (eeval (double n) E (tneg n e))
                 (eeval (double n) E (tneg n f))))
           (nat_add
              (nat_mul (eeval (double n) E (tpos n e))
                 (eeval (double n) E (tneg n f)))
              (nat_mul (eeval (double n) E (tneg n e))
                 (eeval (double n) E (tpos n f)))))
        (refl int_mul (ieval_rep n env e) (ieval_rep n env f))
        (mul_sub_nat (eeval (double n) E (tpos n e))
           (eeval (double n) E (tneg n e)) (eeval (double n) E (tpos n f))
           (eeval (double n) E (tneg n f)))]

{` If the natural identity between the parts holds, which Narya checks by
computation (int_check), the integer identity holds in every
environment. `}
def int_check (n : Nat) (e f : IExpr n) : Bool
  ≔ peq (double n) (norm (double n) (add. (tpos n e) (tneg n f)))
      (norm (double n) (add. (tpos n f) (tneg n e)))

def int_eq (n : Nat) (e f : IExpr n) (h : Id Bool (int_check n e f) true.)
  (env : IEnv n)
  : Id Int (ieval n env e) (ieval n env f)
  ≔
  let E ≔ split_env n env in
  calc
    ieval n env e
    = sub_nat (eeval (double n) E (tpos n e))
        (eeval (double n) E (tneg n e))
        by ieval_rep n env e
    = sub_nat (eeval (double n) E (tpos n f))
        (eeval (double n) E (tneg n f))
        by sub_nat_eq (eeval (double n) E (tpos n e))
             (eeval (double n) E (tneg n e))
             (eeval (double n) E (tpos n f))
             (eeval (double n) E (tneg n f))
             (poly_eq (double n) (add. (tpos n e) (tneg n f))
                (add. (tpos n f) (tneg n e)) h E)
    = ieval n env f
        by ← ieval_rep n env f ∎

{` An example: (x − y)(x + y) = x² − y². `}
def difference_of_squares (x y : Int)
  : Id Int (int_mul (int_sub x y) (int_add x y))
      (int_sub (int_mul x x) (int_mul y y))
  ≔ int_eq 2
      (imul. (isub. (ivar. none.) (ivar. (some. none.)))
         (iadd. (ivar. none.) (ivar. (some. none.))))
      (isub. (imul. (ivar. none.) (ivar. none.))
         (imul. (ivar. (some. none.)) (ivar. (some. none.)))) true.
      (x, (y, ()))

{` Distinct constructors, and equality decided by computation. `}
def IsPos (z : Int) : Type ≔ match z [ pos. _ ↦ Unit | negsuc. _ ↦ Empty ]

def no_pos_eq_negsuc (m n : Nat) (p : Id Int (pos. m) (negsuc. n)) : Empty
  ≔ tr Int IsPos (pos. m) (negsuc. n) p ()

def no_negsuc_eq_pos (m n : Nat) (p : Id Int (negsuc. m) (pos. n)) : Empty
  ≔ no_pos_eq_negsuc n m (inv Int (negsuc. m) (pos. n) p)

def int_eqb (z w : Int) : Bool ≔ match z, w [
| pos. m, pos. n ↦ nat_eqb m n
| pos. _, negsuc. _ ↦ false.
| negsuc. _, pos. _ ↦ false.
| negsuc. m, negsuc. n ↦ nat_eqb m n]

def int_eqb_sound (z w : Int) (h : Id Bool (int_eqb z w) true.)
  : Id Int z w
  ≔ match z, w [
| pos. m, pos. n ↦ pos. (nat_eqb_sound m n h)
| pos. m, negsuc. n ↦
    absurd (Id Int (pos. m) (negsuc. n)) (no_false_eq_true h)
| negsuc. m, pos. n ↦
    absurd (Id Int (negsuc. m) (pos. n)) (no_false_eq_true h)
| negsuc. m, negsuc. n ↦ negsuc. (nat_eqb_sound m n h)]

def int_eqb_refl (z : Int) : Id Bool (int_eqb z z) true. ≔ match z [
| pos. n ↦ nat_eqb_refl n
| negsuc. n ↦ nat_eqb_refl n]

def int_eqb_complete (z w : Int) (p : Id Int z w)
  : Id Bool (int_eqb z w) true.
  ≔ tr Int (x ↦ Id Bool (int_eqb z x) true.) z w p (int_eqb_refl z)

{` Int is a set, by encode–decode: an identification of integers is one
of their natural parts under the same constructor. `}
def IntCode (z w : Int) : Type ≔ match z, w [
| pos. m, pos. n ↦ NatCode m n
| pos. _, negsuc. _ ↦ Empty
| negsuc. _, pos. _ ↦ Empty
| negsuc. m, negsuc. n ↦ NatCode m n]

def int_code_prop (z w : Int) : IsProp (IntCode z w) ≔ match z, w [
| pos. m, pos. n ↦ nat_code_prop m n
| pos. _, negsuc. _ ↦ c ↦ match c [ ]
| negsuc. _, pos. _ ↦ c ↦ match c [ ]
| negsuc. m, negsuc. n ↦ nat_code_prop m n]

def int_encode (z w : Int) (p : Id Int z w) : IntCode z w ≔ match p [
| pos. q ⤇ nat_encode q.0 q.1 q.2
| negsuc. q ⤇ nat_encode q.0 q.1 q.2]

def int_decode (z w : Int) (c : IntCode z w) : Id Int z w ≔ match z, w [
| pos. m, pos. n ↦ pos. (nat_decode m n c)
| pos. _, negsuc. _ ↦ match c [ ]
| negsuc. _, pos. _ ↦ match c [ ]
| negsuc. m, negsuc. n ↦ negsuc. (nat_decode m n c)]

def int_decode_encode (z w : Int) (p : Id Int z w)
  : Id (Id Int z w) (int_decode z w (int_encode z w p)) p
  ≔ match p [
| pos. q ⤇ pos. (nat_decode_encode q.0 q.1 q.2)
| negsuc. q ⤇ negsuc. (nat_decode_encode q.0 q.1 q.2)]

def int_is_set : IsSet Int
  ≔ is_set_from_codes Int IntCode int_code_prop int_encode int_decode
      int_decode_encode

{` Sums are associative, and a summand can be cancelled. `}
def int_add_assoc (x y z : Int)
  : Id Int (int_add (int_add x y) z) (int_add x (int_add y z))
  ≔ int_eq 3 (iadd. (iadd. (ix 2 0) (ix 2 1)) (ix 2 2))
      (iadd. (ix 2 0) (iadd. (ix 2 1) (ix 2 2))) true. (x, (y, (z, ())))

def int_add_zero (z : Int) : Id Int (int_add z (pos. 0)) z
  ≔ sub_nat_parts z

def int_neg_add_cancel (z a : Int)
  : Id Int (int_add (int_neg z) (int_add z a)) a
  ≔ int_eq 2 (iadd. (ineg. (ix 1 0)) (iadd. (ix 1 0) (ix 1 1))) (ix 1 1)
      true. (z, (a, ()))

def int_add_cancel_left (z a b : Int)
  (e : Id Int (int_add z a) (int_add z b))
  : Id Int a b
  ≔ calc
  a
  = int_add (int_neg z) (int_add z a)
      by ← int_neg_add_cancel z a
  = int_add (int_neg z) (int_add z b)
      by ap (int_add (int_neg z)) e
  = b
      by int_neg_add_cancel z b ∎

def int_add_sub_cancel (z w : Int) : Id Int (int_add z (int_sub w z)) w
  ≔ int_eq 2 (iadd. (ix 1 0) (isub. (ix 1 1) (ix 1 0))) (ix 1 1) true.
      (z, (w, ()))

def int_add_neg_sub (z w : Int)
  : Id Int (int_add w (int_neg (int_sub w z))) z
  ≔ int_eq 2 (iadd. (ix 1 1) (ineg. (isub. (ix 1 1) (ix 1 0)))) (ix 1 0)
      true. (z, (w, ()))

{` The laws of a commutative ring, by computation. A product of natural
numbers, as integers, is the integer of their product
(int_mul_pos_pos). `}
def int_add_comm (z w : Int) : Id Int (int_add z w) (int_add w z)
  ≔ int_eq 2 (iadd. (ix 1 0) (ix 1 1)) (iadd. (ix 1 1) (ix 1 0)) true.
      (z, (w, ()))

def int_add_zero_left (z : Int) : Id Int (int_add (pos. 0) z) z
  ≔ int_eq 1 (iadd. (ilit. (pos. 0)) (ix 0 0)) (ix 0 0) true. (z, ())

def int_add_neg_left (z : Int) : Id Int (int_add (int_neg z) z) (pos. 0)
  ≔ int_eq 1 (iadd. (ineg. (ix 0 0)) (ix 0 0)) (ilit. (pos. 0)) true.
      (z, ())

def int_mul_assoc (x y z : Int)
  : Id Int (int_mul (int_mul x y) z) (int_mul x (int_mul y z))
  ≔ int_eq 3 (imul. (imul. (ix 2 0) (ix 2 1)) (ix 2 2))
      (imul. (ix 2 0) (imul. (ix 2 1) (ix 2 2))) true. (x, (y, (z, ())))

def int_mul_comm (z w : Int) : Id Int (int_mul z w) (int_mul w z)
  ≔ int_eq 2 (imul. (ix 1 0) (ix 1 1)) (imul. (ix 1 1) (ix 1 0)) true.
      (z, (w, ()))

def int_mul_one_left (z : Int) : Id Int (int_mul (pos. 1) z) z
  ≔ int_eq 1 (imul. (ilit. (pos. 1)) (ix 0 0)) (ix 0 0) true. (z, ())

def int_mul_add (x y z : Int)
  : Id Int (int_mul x (int_add y z)) (int_add (int_mul x y) (int_mul x z))
  ≔ int_eq 3 (imul. (ix 2 0) (iadd. (ix 2 1) (ix 2 2)))
      (iadd. (imul. (ix 2 0) (ix 2 1)) (imul. (ix 2 0) (ix 2 2))) true.
      (x, (y, (z, ())))

def int_mul_pos_pos (m n : Nat)
  : Id Int (int_mul (pos. m) (pos. n)) (pos. (nat_mul m n))
  ≔ ap (sub_nat (nat_mul m n))
      (cat Nat (nat_add zero. (nat_mul zero. n)) (nat_mul zero. n) zero.
         (nat_add_zero_left (nat_mul zero. n)) (nat_mul_zero_left n))

{` Integers whose parts cross-add to the same number are equal. `}
def int_id_from_parts (z w : Int)
  (e : Id Nat (nat_add (plus_part z) (minus_part w))
         (nat_add (plus_part w) (minus_part z)))
  : Id Int z w
  ≔ calc
  z
  = sub_nat (plus_part z) (minus_part z)
      by ← sub_nat_parts z
  = sub_nat (plus_part w) (minus_part w)
      by sub_nat_eq (plus_part z) (minus_part z) (plus_part w)
           (minus_part w) e
  = w
      by sub_nat_parts w ∎

{` The order: z < w when w = z + k + 1 for some natural number k. Any two
integers compare in exactly one of three ways (int_trichotomy), and no
integer lies strictly between z and z + 1 (no_int_between). `}
def IntLt (z w : Int) : Type
  ≔ Pair Nat (k ↦ Id Int (int_add z (pos. (suc. k))) w)

def int_compare (z w d : Int) (e : Id Int (int_sub w z) d)
  : Sum (IntLt z w) (Sum (Id Int z w) (IntLt w z))
  ≔ match d [
| pos. n ↦ match n [
  | zero. ↦
      inr.
        (inl.
           (calc
              z
              = int_add z (pos. 0)
                  by ← int_add_zero z
              = int_add z (int_sub w z)
                  by ap (int_add z) (inv Int (int_sub w z) (pos. 0) e)
              = w
                  by int_add_sub_cancel z w ∎))
  | suc. k ↦
      inl.
        (k,
         cat Int (int_add z (pos. (suc. k))) (int_add z (int_sub w z)) w
           (ap (int_add z) (inv Int (int_sub w z) (pos. (suc. k)) e))
           (int_add_sub_cancel z w))]
| negsuc. k ↦
    inr.
      (inr.
         (k,
          cat Int (int_add w (pos. (suc. k)))
            (int_add w (int_neg (int_sub w z))) z
            (ap (u ↦ int_add w (int_neg u))
               (inv Int (int_sub w z) (negsuc. k) e)) (int_add_neg_sub z w)))]

def int_trichotomy (z w : Int)
  : Sum (IntLt z w) (Sum (Id Int z w) (IntLt w z))
  ≔ int_compare z w (int_sub w z) (refl (int_sub w z))

def no_int_between (z y : Int) (h : IntLt z y)
  (k : IntLt y (int_add z (pos. 1)))
  : Empty
  ≔
  let i ≔ h .fst in
  let j ≔ k .fst in
  let e
    : Id Int (int_add z (int_add (pos. (suc. i)) (pos. (suc. j))))
        (int_add z (pos. 1)) ≔ calc
    int_add z (int_add (pos. (suc. i)) (pos. (suc. j)))
    = int_add (int_add z (pos. (suc. i))) (pos. (suc. j))
        by ← int_add_assoc z (pos. (suc. i)) (pos. (suc. j))
    = int_add y (pos. (suc. j))
        by ap (u ↦ int_add u (pos. (suc. j))) (h .snd)
    = int_add z (pos. 1)
        by k .snd ∎ in
  no_suc_eq_zero (nat_add i j)
    (cat Nat (suc. (nat_add i j)) (nat_add (suc. i) j) zero.
       (inv Nat (nat_add (suc. i) j) (suc. (nat_add i j))
          (nat_add_suc_left i j))
       (suc_injective (nat_add (suc. i) j) zero.
          (ap plus_part
             (int_add_cancel_left z
                (int_add (pos. (suc. i)) (pos. (suc. j))) (pos. 1) e))))

{` The order is a proposition: k is determined by z and w, and Int is a
set. It is irreflexive and transitive, adding an integer preserves it,
0 < 1, and a product of positive integers is positive. `}
def int_lt_prop (z w : Int) : IsProp (IntLt z w) ≔ h h' ↦
  let e : Id Nat (h .fst) (h' .fst)
    ≔ suc_injective (h .fst) (h' .fst)
        (ap plus_part
           (int_add_cancel_left z (pos. (suc. (h .fst)))
              (pos. (suc. (h' .fst)))
              (cat Int (int_add z (pos. (suc. (h .fst)))) w
                 (int_add z (pos. (suc. (h' .fst)))) (h .snd)
                 (inv Int (int_add z (pos. (suc. (h' .fst)))) w (h' .snd)))))
    in
  (e,
   is_prop_over Nat (k ↦ Id Int (int_add z (pos. (suc. k))) w)
     (k ↦ int_is_set (int_add z (pos. (suc. k))) w) (h .fst) (h' .fst) e
     (h .snd) (h' .snd))

def int_lt_irrefl (z : Int) (h : IntLt z z) : Empty
  ≔ no_suc_eq_zero (h .fst)
      (ap plus_part
         (int_add_cancel_left z (pos. (suc. (h .fst))) (pos. 0)
            (cat Int (int_add z (pos. (suc. (h .fst)))) z
               (int_add z (pos. 0)) (h .snd)
               (inv Int (int_add z (pos. 0)) z (int_add_zero z)))))

def int_lt_trans (x y z : Int) (h : IntLt x y) (k : IntLt y z) : IntLt x z
  ≔ (
  nat_add (suc. (h .fst)) (k .fst),
  calc
    int_add x (int_add (pos. (suc. (h .fst))) (pos. (suc. (k .fst))))
    = int_add (int_add x (pos. (suc. (h .fst)))) (pos. (suc. (k .fst)))
        by ← int_add_assoc x (pos. (suc. (h .fst))) (pos. (suc. (k .fst)))
    = int_add y (pos. (suc. (k .fst)))
        by ap (u ↦ int_add u (pos. (suc. (k .fst)))) (h .snd)
    = z
        by k .snd ∎)

def int_lt_add (x y z : Int) (h : IntLt x y)
  : IntLt (int_add x z) (int_add y z)
  ≔ (
  h .fst,
  calc
    int_add (int_add x z) (pos. (suc. (h .fst)))
    = int_add (int_add x (pos. (suc. (h .fst)))) z
        by int_eq 3 (iadd. (iadd. (ix 2 0) (ix 2 1)) (ix 2 2))
             (iadd. (iadd. (ix 2 0) (ix 2 2)) (ix 2 1)) true.
             (x, (z, (pos. (suc. (h .fst)), ())))
    = int_add y z
        by ap (u ↦ int_add u z) (h .snd) ∎)

def int_zero_lt_one : IntLt (pos. 0) (pos. 1) ≔ (0, refl (pos. 1))

def int_mul_pos (x y : Int) (hx : IntLt (pos. 0) x) (hy : IntLt (pos. 0) y)
  : IntLt (pos. 0) (int_mul x y)
  ≔
  let a ≔ nat_add zero. (hx .fst) in
  let b ≔ nat_add zero. (hy .fst) in
  let c ≔ nat_add (nat_mul (suc. a) b) a in
  (c,
   calc
     int_add (pos. 0) (pos. (suc. c))
     = pos. (suc. c)
         by pos. (suc. (nat_add_zero_left c))
     = int_mul (pos. (suc. a)) (pos. (suc. b))
         by ← int_mul_pos_pos (suc. a) (suc. b)
     = int_mul x y
         by refl int_mul (hx .snd) (hy .snd) ∎)

{` Parity: npar n is true when n is odd. The parity of an integer is
the parity of either of its parts' sum, and it turns sums into exclusive
or and products into conjunction. `}
def npar (n : Nat) : Bool ≔ match n [
| zero. ↦ false.
| suc. n ↦ bnot (npar n)]

def npar_add (m n : Nat)
  : Id Bool (npar (nat_add m n)) (bxor (npar m) (npar n))
  ≔ match n [
| zero. ↦
    inv Bool (bxor (npar m) false.) (npar m) (bxor_false_right (npar m))
| suc. n ↦
    cat Bool (bnot (npar (nat_add m n))) (bnot (bxor (npar m) (npar n)))
      (bxor (npar m) (bnot (npar n))) (ap bnot (npar_add m n))
      (inv Bool (bxor (npar m) (bnot (npar n)))
         (bnot (bxor (npar m) (npar n)))
         (bxor_bnot_right (npar m) (npar n)))]

def npar_mul (m n : Nat)
  : Id Bool (npar (nat_mul m n)) (band (npar m) (npar n))
  ≔ match n [
| zero. ↦
    inv Bool (band (npar m) false.) false. (band_false_right (npar m))
| suc. n ↦ calc
    npar (nat_add (nat_mul m n) m)
    = bxor (npar (nat_mul m n)) (npar m)
        by npar_add (nat_mul m n) m
    = bxor (band (npar m) (npar n)) (npar m)
        by ap (x ↦ bxor x (npar m)) (npar_mul m n)
    = band (npar m) (bnot (npar n))
        by bxor_band_self (npar m) (npar n) ∎]

def ipar (z : Int) : Bool ≔ bxor (npar (plus_part z)) (npar (minus_part z))

def ipar_sub_nat (a b : Nat)
  : Id Bool (ipar (sub_nat a b)) (bxor (npar a) (npar b))
  ≔ match b [
| zero. ↦ refl (bxor (npar a) false.)
| suc. b ↦ match a [
  | zero. ↦ refl (bnot (npar b))
  | suc. a ↦
      cat Bool (ipar (sub_nat a b)) (bxor (npar a) (npar b))
        (bxor (bnot (npar a)) (bnot (npar b))) (ipar_sub_nat a b)
        (inv Bool (bxor (bnot (npar a)) (bnot (npar b)))
           (bxor (npar a) (npar b)) (bxor_bnot_bnot (npar a) (npar b)))]]

def ipar_add (z w : Int)
  : Id Bool (ipar (int_add z w)) (bxor (ipar z) (ipar w))
  ≔
  let zp ≔ plus_part z in
  let zm ≔ minus_part z in
  let wp ≔ plus_part w in
  let wm ≔ minus_part w in
  calc
    ipar (int_add z w)
    = bxor (npar (nat_add zp wp)) (npar (nat_add zm wm))
        by ipar_sub_nat (nat_add zp wp) (nat_add zm wm)
    = bxor (bxor (npar zp) (npar wp)) (bxor (npar zm) (npar wm))
        by refl bxor (npar_add zp wp) (npar_add zm wm)
    = bxor (bxor (npar zp) (npar zm)) (bxor (npar wp) (npar wm))
        by bxor_interchange (npar zp) (npar wp) (npar zm) (npar wm) ∎

def ipar_neg (z : Int) : Id Bool (ipar (int_neg z)) (ipar z)
  ≔ cat Bool (ipar (int_neg z))
      (bxor (npar (minus_part z)) (npar (plus_part z))) (ipar z)
      (ipar_sub_nat (minus_part z) (plus_part z))
      (bxor_comm (npar (minus_part z)) (npar (plus_part z)))

def ipar_mul (z w : Int)
  : Id Bool (ipar (int_mul z w)) (band (ipar z) (ipar w))
  ≔
  let zp ≔ plus_part z in
  let zm ≔ minus_part z in
  let wp ≔ plus_part w in
  let wm ≔ minus_part w in
  calc
    ipar (int_mul z w)
    = bxor (npar (nat_add (nat_mul zp wp) (nat_mul zm wm)))
        (npar (nat_add (nat_mul zp wm) (nat_mul zm wp)))
        by ipar_sub_nat (nat_add (nat_mul zp wp) (nat_mul zm wm))
             (nat_add (nat_mul zp wm) (nat_mul zm wp))
    = bxor (bxor (band (npar zp) (npar wp)) (band (npar zm) (npar wm)))
        (bxor (band (npar zp) (npar wm)) (band (npar zm) (npar wp)))
        by refl bxor
             (cat Bool (npar (nat_add (nat_mul zp wp) (nat_mul zm wm)))
                (bxor (npar (nat_mul zp wp)) (npar (nat_mul zm wm)))
                (bxor (band (npar zp) (npar wp)) (band (npar zm) (npar wm)))
                (npar_add (nat_mul zp wp) (nat_mul zm wm))
                (refl bxor (npar_mul zp wp) (npar_mul zm wm)))
             (cat Bool (npar (nat_add (nat_mul zp wm) (nat_mul zm wp)))
                (bxor (npar (nat_mul zp wm)) (npar (nat_mul zm wp)))
                (bxor (band (npar zp) (npar wm)) (band (npar zm) (npar wp)))
                (npar_add (nat_mul zp wm) (nat_mul zm wp))
                (refl bxor (npar_mul zp wm) (npar_mul zm wp)))
    = band (bxor (npar zp) (npar zm)) (bxor (npar wp) (npar wm))
        by bxor_band_expand (npar zp) (npar zm) (npar wp) (npar wm) ∎

{` Absolute values. The absolute value of a product is the product of
the absolute values, so a product of integers is zero only if a factor
is. `}
def iabs (z : Int) : Nat ≔ match z [ pos. n ↦ n | negsuc. n ↦ suc. n ]

def iabs_zero (z : Int) (h : Id Nat (iabs z) zero.) : Id Int z (pos. zero.)
  ≔ match z [
| pos. n ↦ pos. h
| negsuc. n ↦ absurd (Id Int (negsuc. n) (pos. zero.)) (no_suc_eq_zero n h)]

def iabs_sub_nat_zero_left (b : Nat) : Id Nat (iabs (sub_nat zero. b)) b
  ≔ match b [ zero. ↦ zero. | suc. b ↦ suc. (refl b) ]

def zero_mul_sum (n : Nat) : Id Nat (nat_add zero. (nat_mul zero. n)) zero.
  ≔ cat Nat (nat_add zero. (nat_mul zero. n)) (nat_mul zero. n) zero.
      (nat_add_zero_left (nat_mul zero. n)) (nat_mul_zero_left n)

def abs_mul (z w : Int)
  : Id Nat (iabs (int_mul z w)) (nat_mul (iabs z) (iabs w))
  ≔ match z, w [
| pos. m, pos. n ↦ ap (k ↦ iabs (sub_nat (nat_mul m n) k)) (zero_mul_sum n)
| pos. m, negsuc. n ↦
    cat Nat
      (iabs
         (sub_nat (nat_add zero. (nat_mul zero. n)) (nat_mul m (suc. n))))
      (iabs (sub_nat zero. (nat_mul m (suc. n)))) (nat_mul m (suc. n))
      (ap (k ↦ iabs (sub_nat k (nat_mul m (suc. n)))) (zero_mul_sum n))
      (iabs_sub_nat_zero_left (nat_mul m (suc. n)))
| negsuc. m, pos. n ↦
    cat Nat
      (iabs
         (sub_nat (nat_mul zero. n) (nat_add zero. (nat_mul (suc. m) n))))
      (iabs (sub_nat zero. (nat_mul (suc. m) n))) (nat_mul (suc. m) n)
      (ap iabs
         (refl sub_nat (nat_mul_zero_left n)
            (nat_add_zero_left (nat_mul (suc. m) n))))
      (iabs_sub_nat_zero_left (nat_mul (suc. m) n))
| negsuc. m, negsuc. n ↦
    ap iabs
      (refl sub_nat (nat_add_zero_left (nat_mul (suc. m) (suc. n)))
         (nat_mul_zero_left n))]

def nat_add_eq_zero_left (a b : Nat) (h : Id Nat (nat_add a b) zero.)
  : Id Nat a zero.
  ≔ match b [
| zero. ↦ h
| suc. b ↦ absurd (Id Nat a zero.) (no_suc_eq_zero (nat_add a b) h)]

def nat_add_eq_zero_right (a b : Nat) (h : Id Nat (nat_add a b) zero.)
  : Id Nat b zero.
  ≔ match b [
| zero. ↦ zero.
| suc. b ↦ absurd (Id Nat (suc. b) zero.) (no_suc_eq_zero (nat_add a b) h)]

def nat_mul_eq_zero (m n : Nat) (h : Id Nat (nat_mul m n) zero.)
  : Sum (Id Nat m zero.) (Id Nat n zero.)
  ≔ match n [
| zero. ↦ inr. zero.
| suc. n ↦ inl. (nat_add_eq_zero_right (nat_mul m n) m h)]

def int_mul_eq_zero (z w : Int) (h : Id Int (int_mul z w) (pos. zero.))
  : Sum (Id Int z (pos. zero.)) (Id Int w (pos. zero.))
  ≔ match
      nat_mul_eq_zero (iabs z) (iabs w)
        (cat Nat (nat_mul (iabs z) (iabs w)) (iabs (int_mul z w)) zero.
           (inv Nat (iabs (int_mul z w)) (nat_mul (iabs z) (iabs w))
              (abs_mul z w)) (ap iabs h)) [
| inl. p ↦ inl. (iabs_zero z p)
| inr. q ↦ inr. (iabs_zero w q)]

{` Powers. The absolute value of a power is the power of the absolute
value, and 1 is the only integer whose fifth power is 1. `}
def ipow (z : Int) (k : Nat) : Int ≔ match k [
| zero. ↦ pos. 1
| suc. k ↦ int_mul (ipow z k) z]

def abs_pow (z : Int) (k : Nat)
  : Id Nat (iabs (ipow z k)) (npow (iabs z) k)
  ≔ match k [
| zero. ↦ suc. zero.
| suc. k ↦
    cat Nat (iabs (int_mul (ipow z k) z))
      (nat_mul (iabs (ipow z k)) (iabs z))
      (nat_mul (npow (iabs z) k) (iabs z)) (abs_mul (ipow z k) z)
      (ap (x ↦ nat_mul x (iabs z)) (abs_pow z k))]

def nat_mul_eq_one_right (m n : Nat) (h : Id Nat (nat_mul m n) 1)
  : Id Nat n 1
  ≔ match n [
| zero. ↦ absurd (Id Nat zero. 1) (no_zero_eq_suc zero. h)
| suc. n ↦ match n [
  | zero. ↦ suc. zero.
  | suc. n ↦ match m [
    | zero. ↦
        absurd (Id Nat (suc. (suc. n)) 1)
          (no_zero_eq_suc zero.
             (cat Nat zero. (nat_mul zero. (suc. (suc. n))) 1
                (inv Nat (nat_mul zero. (suc. (suc. n))) zero.
                   (nat_mul_zero_left (suc. (suc. n)))) h))
    | suc. m ↦
        absurd (Id Nat (suc. (suc. n)) 1)
          (no_suc_eq_zero (nat_add (nat_mul (suc. m) n) m)
             (nat_add_eq_zero_left (nat_mul (suc. m) (suc. n)) m
                (suc_injective (nat_add (nat_mul (suc. m) (suc. n)) m)
                   zero. h)))]]]

def fifth_root_one (z : Int) (h : Id Int (ipow z 5) (pos. 1))
  : Id Int z (pos. 1)
  ≔ fifth_root_from_abs z
      (nat_mul_eq_one_right (npow (iabs z) 4) (iabs z)
         (cat Nat (npow (iabs z) 5) (iabs (ipow z 5)) 1
            (inv Nat (iabs (ipow z 5)) (npow (iabs z) 5) (abs_pow z 5))
            (ap iabs h))) h

and fifth_root_from_abs (z : Int) (one : Id Nat (iabs z) 1)
  (h : Id Int (ipow z 5) (pos. 1))
  : Id Int z (pos. 1)
  ≔ match z [
| pos. n ↦ pos. one
| negsuc. n ↦
    absurd (Id Int (negsuc. n) (pos. 1))
      (no_negsuc_eq_pos zero. 1
         (cat Int (ipow (negsuc. zero.) 5) (ipow (negsuc. n) 5) (pos. 1)
            (ap (k ↦ ipow (negsuc. k) 5)
               (inv Nat n zero. (suc_injective n zero. one))) h))]

{` 1 − t − t² is never zero: t² + t = t (t + 1) is even. `}
def bxor_band_self_self (a : Bool) : Id Bool (bxor (band a a) a) false.
  ≔ match a [ true. ↦ false. | false. ↦ false. ]

def no_integer_root (t : Int)
  (h : Id Int (int_add (int_mul t t) t) (pos. 1))
  : Empty
  ≔ no_false_eq_true
      (cat Bool false. (bxor (band (ipar t) (ipar t)) (ipar t)) true.
         (inv Bool (bxor (band (ipar t) (ipar t)) (ipar t)) false.
            (bxor_band_self_self (ipar t)))
         (calc
            bxor (band (ipar t) (ipar t)) (ipar t)
            = bxor (ipar (int_mul t t)) (ipar t)
                by ← ap (x ↦ bxor x (ipar t)) (ipar_mul t t)
            = ipar (int_add (int_mul t t) t)
                by ← ipar_add (int_mul t t) t
            = true.
                by ap ipar h ∎))

{` The triangle inequality, squares, and small integers. `}
def iabs_parts (z : Int)
  : Id Nat (iabs z) (nat_add (plus_part z) (minus_part z))
  ≔ match z [
| pos. n ↦ refl n
| negsuc. n ↦
    inv Nat (nat_add zero. (suc. n)) (suc. n) (nat_add_zero_left (suc. n))]

def iabs_sub_nat_le (a b : Nat) : Le (iabs (sub_nat a b)) (nat_add a b)
  ≔ match b [
| zero. ↦ le_refl a
| suc. b ↦ match a [
  | zero. ↦
      le_from_id_upper (suc. b) (suc. b) (nat_add zero. (suc. b))
        (inv Nat (nat_add zero. (suc. b)) (suc. b)
           (nat_add_zero_left (suc. b))) (le_refl (suc. b))
  | suc. a ↦
      le_trans (iabs (sub_nat a b)) (nat_add a b)
        (nat_add (suc. a) (suc. b)) (iabs_sub_nat_le a b)
        (le_from_id_upper (nat_add a b) (suc. (suc. (nat_add a b)))
           (nat_add (suc. a) (suc. b))
           (inv Nat (suc. (nat_add (suc. a) b)) (suc. (suc. (nat_add a b)))
              (suc. (nat_add_suc_left a b)))
           (le_trans (nat_add a b) (suc. (nat_add a b))
              (suc. (suc. (nat_add a b))) (le_suc (nat_add a b))
              (le_suc (suc. (nat_add a b)))))]]

def abs_add_le (x y : Int)
  : Le (iabs (int_add x y)) (nat_add (iabs x) (iabs y))
  ≔
  let xp ≔ plus_part x in
  let xm ≔ minus_part x in
  let yp ≔ plus_part y in
  let ym ≔ minus_part y in
  le_from_id_upper (iabs (int_add x y))
    (nat_add (nat_add xp yp) (nat_add xm ym)) (nat_add (iabs x) (iabs y))
    (calc
       nat_add (nat_add xp yp) (nat_add xm ym)
       = nat_add (nat_add xp xm) (nat_add yp ym)
           by nat_add_interchange xp yp xm ym
       = nat_add (iabs x) (iabs y)
           by ← refl nat_add (iabs_parts x) (iabs_parts y) ∎)
    (iabs_sub_nat_le (nat_add xp yp) (nat_add xm ym))

def sq_nonneg (t : Int)
  : Id Int (int_mul t t) (pos. (nat_mul (iabs t) (iabs t)))
  ≔ match t [
| pos. n ↦ ap (k ↦ sub_nat (nat_mul n n) k) (zero_mul_sum n)
| negsuc. n ↦
    refl sub_nat (nat_add_zero_left (nat_mul (suc. n) (suc. n)))
      (nat_mul_zero_left n)]

def int_zero_dec (z : Int) : Sum (Id Int z (pos. 0)) (Le 1 (iabs z))
  ≔ match z [
| pos. n ↦ match n [ zero. ↦ inl. (pos. zero.) | suc. _ ↦ inr. () ]
| negsuc. _ ↦ inr. ()]

{` An integer of absolute value less than 2 is 0, 1 or −1. `}
def small_int (z : Int) (h : Not (Le 2 (iabs z)))
  : Sum (Id Int z (pos. 0))
      (Sum (Id Int z (pos. 1)) (Id Int z (negsuc. 0)))
  ≔ match z [
| pos. n ↦ match n [
  | zero. ↦ inl. (pos. zero.)
  | suc. n ↦ match n [
    | zero. ↦ inr. (inl. (pos. (suc. zero.)))
    | suc. n ↦
        absurd
          (Sum (Id Int (pos. (suc. (suc. n))) (pos. 0))
             (Sum (Id Int (pos. (suc. (suc. n))) (pos. 1))
                (Id Int (pos. (suc. (suc. n))) (negsuc. 0)))) (h ())]]
| negsuc. n ↦ match n [
  | zero. ↦ inr. (inr. (negsuc. zero.))
  | suc. n ↦
      absurd
        (Sum (Id Int (negsuc. (suc. n)) (pos. 0))
           (Sum (Id Int (negsuc. (suc. n)) (pos. 1))
              (Id Int (negsuc. (suc. n)) (negsuc. 0)))) (h ())]]

{` The units: an integer with a positive power equal to 1 is 1 or −1. `}
def unit_from_abs (z : Int) (one : Id Nat (iabs z) 1)
  : Sum (Id Int z (pos. 1)) (Id Int z (negsuc. 0))
  ≔ match z [
| pos. n ↦ inl. (pos. one)
| negsuc. n ↦ inr. (negsuc. (suc_injective n zero. one))]

def unit_of_pow (z : Int) (m : Nat) (h : Id Int (ipow z (suc. m)) (pos. 1))
  : Sum (Id Int z (pos. 1)) (Id Int z (negsuc. 0))
  ≔ unit_from_abs z
      (nat_mul_eq_one_right (npow (iabs z) m) (iabs z)
         (cat Nat (npow (iabs z) (suc. m)) (iabs (ipow z (suc. m))) 1
            (inv Nat (iabs (ipow z (suc. m))) (npow (iabs z) (suc. m))
               (abs_pow z (suc. m))) (ap iabs h)))

{` The order z ≤ w when w = z + k for some natural number k. It is a
proposition, reflexive, transitive and antisymmetric. `}
def IntLe (z w : Int) : Type ≔ Pair Nat (k ↦ Id Int (int_add z (pos. k)) w)

def int_le_prop (z w : Int) : IsProp (IntLe z w) ≔ h h' ↦
  let e : Id Nat (h .fst) (h' .fst)
    ≔ ap plus_part
        (int_add_cancel_left z (pos. (h .fst)) (pos. (h' .fst))
           (cat Int (int_add z (pos. (h .fst))) w
              (int_add z (pos. (h' .fst))) (h .snd)
              (inv Int (int_add z (pos. (h' .fst))) w (h' .snd)))) in
  (e,
   is_prop_over Nat (k ↦ Id Int (int_add z (pos. k)) w)
     (k ↦ int_is_set (int_add z (pos. k)) w) (h .fst) (h' .fst) e (h .snd)
     (h' .snd))

def int_le_refl (z : Int) : IntLe z z ≔ (zero., int_add_zero z)

def int_le_trans (x y z : Int) (h : IntLe x y) (k : IntLe y z) : IntLe x z
  ≔ (
  nat_add (h .fst) (k .fst),
  calc
    int_add x (int_add (pos. (h .fst)) (pos. (k .fst)))
    = int_add (int_add x (pos. (h .fst))) (pos. (k .fst))
        by ← int_add_assoc x (pos. (h .fst)) (pos. (k .fst))
    = int_add y (pos. (k .fst))
        by ap (u ↦ int_add u (pos. (k .fst))) (h .snd)
    = z
        by k .snd ∎)

def int_le_antisym (z w : Int) (h : IntLe z w) (k : IntLe w z) : Id Int z w
  ≔
  let e : Id Nat (nat_add (h .fst) (k .fst)) zero.
    ≔ ap plus_part
        (int_add_cancel_left z (pos. (nat_add (h .fst) (k .fst)))
           (pos. zero.)
           (calc
              int_add z (int_add (pos. (h .fst)) (pos. (k .fst)))
              = int_add (int_add z (pos. (h .fst))) (pos. (k .fst))
                  by ← int_add_assoc z (pos. (h .fst)) (pos. (k .fst))
              = int_add w (pos. (k .fst))
                  by ap (u ↦ int_add u (pos. (k .fst))) (h .snd)
              = z
                  by k .snd
              = int_add z (pos. zero.)
                  by ← int_add_zero z ∎)) in
  calc
    z
    = int_add z (pos. zero.)
        by ← int_add_zero z
    = int_add z (pos. (h .fst))
        by ← ap (j ↦ int_add z (pos. j))
               (nat_add_eq_zero_left (h .fst) (k .fst) e)
    = w
        by h .snd ∎

{` The two orders together. z < w gives z ≤ w (int_le_from_lt); an
integer at most a second that is below a third is below the third, and
one below a second that is at most a third is below the third
(int_le_lt_trans, int_lt_le_trans). An upper bound can be rewritten
along an identification, keeping the difference (int_le_from_id_upper),
and z ≤ w excludes w < z (no_lt_from_le). The order is decidable
(int_lt_dec), with w ≤ z when z < w fails (int_le_from_not_lt). If
j + d + 1 ≤ t + d then j < t (int_lt_from_add_le). `}
def int_le_from_lt (z w : Int) (h : IntLt z w) : IntLe z w ≔ (
  suc. (h .fst),
  h .snd)

def int_le_lt_trans (x y z : Int) (h : IntLe x y) (k : IntLt y z)
  : IntLt x z
  ≔ (
  nat_add (h .fst) (k .fst),
  calc
    int_add x (int_add (pos. (h .fst)) (pos. (suc. (k .fst))))
    = int_add (int_add x (pos. (h .fst))) (pos. (suc. (k .fst)))
        by ← int_add_assoc x (pos. (h .fst)) (pos. (suc. (k .fst)))
    = int_add y (pos. (suc. (k .fst)))
        by ap (u ↦ int_add u (pos. (suc. (k .fst)))) (h .snd)
    = z
        by k .snd ∎)

def int_lt_le_trans (x y z : Int) (h : IntLt x y) (k : IntLe y z)
  : IntLt x z
  ≔ (
  nat_add (h .fst) (k .fst),
  calc
    int_add x (pos. (suc. (nat_add (h .fst) (k .fst))))
    = int_add x (int_add (pos. (suc. (h .fst))) (pos. (k .fst)))
        by ← ap (j ↦ int_add x (pos. j))
               (nat_add_suc_left (h .fst) (k .fst))
    = int_add (int_add x (pos. (suc. (h .fst)))) (pos. (k .fst))
        by ← int_add_assoc x (pos. (suc. (h .fst))) (pos. (k .fst))
    = int_add y (pos. (k .fst))
        by ap (u ↦ int_add u (pos. (k .fst))) (h .snd)
    = z
        by k .snd ∎)

def int_le_from_id_upper (z w w' : Int) (e : Id Int w w') (h : IntLe z w)
  : IntLe z w'
  ≔ (h .fst, cat Int (int_add z (pos. (h .fst))) w w' (h .snd) e)

def no_lt_from_le (z w : Int) (h : IntLe z w) (k : IntLt w z) : Empty
  ≔ int_lt_irrefl z (int_le_lt_trans z w z h k)

def int_lt_dec (z w : Int) : Dec (IntLt z w) ≔ match int_trichotomy z w [
| inl. h ↦ inl. h
| inr. c ↦ match c [
  | inl. e ↦ inr. (h ↦ int_lt_irrefl w (tr Int (x ↦ IntLt x w) z w e h))
  | inr. h' ↦ inr. (h ↦ int_lt_irrefl z (int_lt_trans z w z h h'))]]

def int_le_from_not_lt (z w : Int) (h : Not (IntLt z w)) : IntLe w z
  ≔ match int_trichotomy z w [
| inl. l ↦ absurd (IntLe w z) (h l)
| inr. c ↦ match c [
  | inl. e ↦ (
      zero.,
      cat Int (int_add w (pos. zero.)) w z (int_add_zero w) (inv Int z w e))
  | inr. l ↦ int_le_from_lt w z l]]

def int_lt_from_add_le (j t : Int) (d : Nat)
  (h : IntLe (int_add j (pos. (suc. d))) (int_add t (pos. d)))
  : IntLt j t
  ≔ (
  h .fst,
  int_add_cancel_left (pos. d) (int_add j (pos. (suc. (h .fst)))) t
    (calc
       int_add (pos. d) (int_add j (pos. (suc. (h .fst))))
       = int_add (int_add j (pos. (suc. d))) (pos. (h .fst))
           by int_eq 3
                (iadd. (ix 2 1)
                   (iadd. (ix 2 0) (iadd. (ix 2 2) (ilit. (pos. 1)))))
                (iadd. (iadd. (ix 2 0) (iadd. (ix 2 1) (ilit. (pos. 1))))
                   (ix 2 2)) true. (j, (pos. d, (pos. (h .fst), ())))
       = int_add t (pos. d)
           by h .snd
       = int_add (pos. d) t
           by int_add_comm t (pos. d) ∎))

{` Differences of equal numbers vanish, and the difference of pos. a and
pos. b is sub_nat a b. `}
def sub_nat_self (x : Nat) : Id Int (sub_nat x x) (pos. zero.) ≔ match x [
| zero. ↦ refl (pos. zero.)
| suc. x ↦ sub_nat_self x]

def int_sub_pos (a b : Nat)
  : Id Int (int_sub (pos. a) (pos. b)) (sub_nat a b)
  ≔ cat Int (int_add (sub_nat a zero.) (sub_nat zero. b))
      (sub_nat (nat_add a zero.) (nat_add zero. b)) (sub_nat a b)
      (add_sub_nat a zero. zero. b) (ap (sub_nat a) (nat_add_zero_left b))

{` Sums of integer vectors. Sums add, a sum of natural numbers is the
natural sum, a sum of differences of natural numbers is the difference
of the sums, and a constant factor comes out. `}
def int_sum (n : Nat) (f : Fin n → Int) : Int ≔ match n [
| zero. ↦ pos. zero.
| suc. n ↦ int_add (f none.) (int_sum n (j ↦ f (some. j)))]

def int_sum_ext (n : Nat) (f g : Fin n → Int)
  (h : (k : Fin n) → Id Int (f k) (g k))
  : Id Int (int_sum n f) (int_sum n g)
  ≔ ap (int_sum n) (funext (Fin n) Int f g h)

def int_sum_add (n : Nat) (f g : Fin n → Int)
  : Id Int (int_sum n (k ↦ int_add (f k) (g k)))
      (int_add (int_sum n f) (int_sum n g))
  ≔ match n [
| zero. ↦ refl (pos. zero.)
| suc. n ↦ calc
    int_add (int_add (f none.) (g none.))
      (int_sum n (k ↦ int_add (f (some. k)) (g (some. k))))
    = int_add (int_add (f none.) (g none.))
        (int_add (int_sum n (k ↦ f (some. k)))
           (int_sum n (k ↦ g (some. k))))
        by ap (int_add (int_add (f none.) (g none.)))
             (int_sum_add n (k ↦ f (some. k)) (k ↦ g (some. k)))
    = int_add (int_add (f none.) (int_sum n (k ↦ f (some. k))))
        (int_add (g none.) (int_sum n (k ↦ g (some. k))))
        by int_eq 4
             (iadd. (iadd. (ix 3 0) (ix 3 1)) (iadd. (ix 3 2) (ix 3 3)))
             (iadd. (iadd. (ix 3 0) (ix 3 2)) (iadd. (ix 3 1) (ix 3 3)))
             true.
             (f none.,
              (g none.,
               (int_sum n (k ↦ f (some. k)),
                (int_sum n (k ↦ g (some. k)), ())))) ∎]

def int_sum_pos (n : Nat) (f : Fin n → Nat)
  : Id Int (int_sum n (k ↦ pos. (f k))) (pos. (fin_sum n f))
  ≔ match n [
| zero. ↦ refl (pos. zero.)
| suc. n ↦ ap (int_add (pos. (f none.))) (int_sum_pos n (k ↦ f (some. k)))]

def int_sum_sub_nat (n : Nat) (a b : Fin n → Nat)
  : Id Int (int_sum n (k ↦ sub_nat (a k) (b k)))
      (sub_nat (fin_sum n a) (fin_sum n b))
  ≔ match n [
| zero. ↦ refl (pos. zero.)
| suc. n ↦ calc
    int_add (sub_nat (a none.) (b none.))
      (int_sum n (k ↦ sub_nat (a (some. k)) (b (some. k))))
    = int_add (sub_nat (a none.) (b none.))
        (sub_nat (fin_sum n (k ↦ a (some. k)))
           (fin_sum n (k ↦ b (some. k))))
        by ap (int_add (sub_nat (a none.) (b none.)))
             (int_sum_sub_nat n (k ↦ a (some. k)) (k ↦ b (some. k)))
    = sub_nat (nat_add (a none.) (fin_sum n (k ↦ a (some. k))))
        (nat_add (b none.) (fin_sum n (k ↦ b (some. k))))
        by add_sub_nat (a none.) (b none.) (fin_sum n (k ↦ a (some. k)))
             (fin_sum n (k ↦ b (some. k))) ∎]

def int_sum_mul_left (n : Nat) (c : Int) (f : Fin n → Int)
  : Id Int (int_sum n (k ↦ int_mul c (f k))) (int_mul c (int_sum n f))
  ≔ match n [
| zero. ↦ refl (pos. zero.)
| suc. n ↦ calc
    int_add (int_mul c (f none.)) (int_sum n (k ↦ int_mul c (f (some. k))))
    = int_add (int_mul c (f none.))
        (int_mul c (int_sum n (k ↦ f (some. k))))
        by ap (int_add (int_mul c (f none.)))
             (int_sum_mul_left n c (k ↦ f (some. k)))
    = int_mul c (int_add (f none.) (int_sum n (k ↦ f (some. k))))
        by ← int_mul_add c (f none.) (int_sum n (k ↦ f (some. k))) ∎]
