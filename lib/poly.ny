{` Identities between polynomial expressions in natural numbers, proved
by computation.

An expression in n variables (Expr) is evaluated in an environment of n
numbers (eeval), and normalised to a polynomial in Horner form (norm). A
polynomial in n + 1 variables is the list of its coefficients, which are
polynomials in the last n variables, of the powers of the first. The
normal form has the value of the expression in every environment
(norm_sound). A computed test (peq) compares two normal forms, ignoring
zero coefficients at the end. When Narya evaluates the test to true, the
two expressions are equal in every environment (poly_eq). This is proof
by reflection: one soundness proof replaces a chain of rewriting steps
for each identity. Only soundness is proved: that the test succeeds on
every identity that holds in every environment is not formalised. `}

import "prelude"
import "id"
import "nat"
import "arith"
import "fin"
import "bool"

{` Environments and polynomials in Horner form. `}
def Env (n : Nat) : Type ≔ match n [
| zero. ↦ Unit
| suc. n ↦ Prod Nat (Env n)]

def lookup (n : Nat) (env : Env n) (i : Fin n) : Nat ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [ none. ↦ env .fst | some. i ↦ lookup n (env .snd) i ]]

def Poly (n : Nat) : Type ≔ match n [
| zero. ↦ Nat
| suc. n ↦ List (Poly n)]

def peval (n : Nat) (env : Env n) (p : Poly n) : Nat ≔ match n [
| zero. ↦ p
| suc. n ↦ peval_list n (env .fst) (env .snd) p]

and peval_list (n : Nat) (x : Nat) (env : Env n) (p : List (Poly n)) : Nat
  ≔ match p [
| nil. ↦ zero.
| cons. c p ↦ nat_add (peval n env c) (nat_mul x (peval_list n x env p))]

{` Constants, variables, sums and products. `}
def pzero (n : Nat) : Poly n ≔ match n [ zero. ↦ zero. | suc. _ ↦ nil. ]

def pconst (n : Nat) (c : Nat) : Poly n ≔ match n [
| zero. ↦ c
| suc. n ↦ cons. (pconst n c) nil.]

def pvar (n : Nat) (i : Fin n) : Poly n ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ cons. (pzero n) (cons. (pconst n 1) nil.)
  | some. i ↦ cons. (pvar n i) nil.]]

def padd (n : Nat) (p q : Poly n) : Poly n ≔ match n [
| zero. ↦ nat_add p q
| suc. n ↦ padd_list n p q]

and padd_list (n : Nat) (p q : List (Poly n)) : List (Poly n) ≔ match p [
| nil. ↦ q
| cons. a p ↦ match q [
  | nil. ↦ cons. a p
  | cons. b q ↦ cons. (padd n a b) (padd_list n p q)]]

def pmul (n : Nat) (p q : Poly n) : Poly n ≔ match n [
| zero. ↦ nat_mul p q
| suc. n ↦ pmul_list n p q]

and pmul_list (n : Nat) (p q : List (Poly n)) : List (Poly n) ≔ match p [
| nil. ↦ nil.
| cons. a p ↦
    padd_list n (pscale n a q) (cons. (pzero n) (pmul_list n p q))]

and pscale (n : Nat) (a : Poly n) (q : List (Poly n)) : List (Poly n)
  ≔ match q [ nil. ↦ nil. | cons. b q ↦ cons. (pmul n a b) (pscale n a q) ]

{` The computed comparison. `}
def nat_eqb (m n : Nat) : Bool ≔ match m, n [
| zero., zero. ↦ true.
| zero., suc. _ ↦ false.
| suc. _, zero. ↦ false.
| suc. m, suc. n ↦ nat_eqb m n]

def pzero_test (n : Nat) (p : Poly n) : Bool ≔ match n [
| zero. ↦ nat_eqb p zero.
| suc. n ↦ pzero_list n p]

and pzero_list (n : Nat) (p : List (Poly n)) : Bool ≔ match p [
| nil. ↦ true.
| cons. a p ↦ band (pzero_test n a) (pzero_list n p)]

def peq (n : Nat) (p q : Poly n) : Bool ≔ match n [
| zero. ↦ nat_eqb p q
| suc. n ↦ peq_list n p q]

and peq_list (n : Nat) (p q : List (Poly n)) : Bool ≔ match p [
| nil. ↦ pzero_list n q
| cons. a p ↦ match q [
  | nil. ↦ pzero_list n (cons. a p)
  | cons. b q ↦ band (peq n a b) (peq_list n p q)]]

{` Soundness of the operations. `}
def nat_eqb_sound (m n : Nat) (h : Id Bool (nat_eqb m n) true.)
  : Id Nat m n
  ≔ match m, n [
| zero., zero. ↦ zero.
| zero., suc. n ↦ absurd (Id Nat zero. (suc. n)) (no_false_eq_true h)
| suc. m, zero. ↦ absurd (Id Nat (suc. m) zero.) (no_false_eq_true h)
| suc. m, suc. n ↦ suc. (nat_eqb_sound m n h)]

def nat_eqb_refl (n : Nat) : Id Bool (nat_eqb n n) true. ≔ match n [
| zero. ↦ true.
| suc. n ↦ nat_eqb_refl n]

def peval_pzero (n : Nat) (env : Env n)
  : Id Nat (peval n env (pzero n)) zero.
  ≔ match n [ zero. ↦ zero. | suc. _ ↦ zero. ]

def peval_pconst (n : Nat) (env : Env n) (c : Nat)
  : Id Nat (peval n env (pconst n c)) c
  ≔ match n [ zero. ↦ refl c | suc. n ↦ peval_pconst n (env .snd) c ]

def peval_pvar (n : Nat) (env : Env n) (i : Fin n)
  : Id Nat (peval n env (pvar n i)) (lookup n env i)
  ≔ match n [
| zero. ↦ match i [ ]
| suc. n ↦ match i [
  | none. ↦ calc
      nat_add (peval n (env .snd) (pzero n))
        (nat_mul (env .fst) (peval n (env .snd) (pconst n 1)))
      = nat_add zero. (nat_mul (env .fst) 1)
          by refl nat_add (peval_pzero n (env .snd))
               (refl (nat_mul (env .fst)) (peval_pconst n (env .snd) 1))
      = nat_add zero. (env .fst)
          by nat_add_zero_left (nat_add zero. (env .fst))
      = env .fst
          by nat_add_zero_left (env .fst) ∎
  | some. i ↦ peval_pvar n (env .snd) i]]

def peval_padd (n : Nat) (env : Env n) (p q : Poly n)
  : Id Nat (peval n env (padd n p q))
      (nat_add (peval n env p) (peval n env q))
  ≔ match n [
| zero. ↦ refl (nat_add p q)
| suc. n ↦ peval_padd_list n (env .fst) (env .snd) p q]

and peval_padd_list (n : Nat) (x : Nat) (env : Env n) (p q : List (Poly n))
  : Id Nat (peval_list n x env (padd_list n p q))
      (nat_add (peval_list n x env p) (peval_list n x env q))
  ≔ match p [
| nil. ↦
    inv Nat (nat_add zero. (peval_list n x env q)) (peval_list n x env q)
      (nat_add_zero_left (peval_list n x env q))
| cons. a p ↦ match q [
  | nil. ↦ refl (peval_list n x env (cons. a p))
  | cons. b q ↦
      let A ≔ peval n env a in
      let B ≔ peval n env b in
      let P ≔ peval_list n x env p in
      let Q ≔ peval_list n x env q in
      calc
        nat_add (peval n env (padd n a b))
          (nat_mul x (peval_list n x env (padd_list n p q)))
        = nat_add (nat_add A B) (nat_mul x (nat_add P Q))
            by refl nat_add (peval_padd n env a b)
                 (refl (nat_mul x) (peval_padd_list n x env p q))
        = nat_add (nat_add A B) (nat_add (nat_mul x P) (nat_mul x Q))
            by refl (nat_add (nat_add A B)) (nat_mul_add_left x P Q)
        = nat_add (nat_add A (nat_mul x P)) (nat_add B (nat_mul x Q))
            by nat_add_interchange A B (nat_mul x P) (nat_mul x Q) ∎]]

def peval_pmul (n : Nat) (env : Env n) (p q : Poly n)
  : Id Nat (peval n env (pmul n p q))
      (nat_mul (peval n env p) (peval n env q))
  ≔ match n [
| zero. ↦ refl (nat_mul p q)
| suc. n ↦ peval_pmul_list n (env .fst) (env .snd) p q]

and peval_pmul_list (n : Nat) (x : Nat) (env : Env n) (p q : List (Poly n))
  : Id Nat (peval_list n x env (pmul_list n p q))
      (nat_mul (peval_list n x env p) (peval_list n x env q))
  ≔ match p [
| nil. ↦
    inv Nat (nat_mul zero. (peval_list n x env q)) zero.
      (nat_mul_zero_left (peval_list n x env q))
| cons. a p ↦
    let A ≔ peval n env a in
    let P ≔ peval_list n x env p in
    let Q ≔ peval_list n x env q in
    calc
      peval_list n x env
        (padd_list n (pscale n a q) (cons. (pzero n) (pmul_list n p q)))
      = nat_add (peval_list n x env (pscale n a q))
          (nat_add (peval n env (pzero n))
             (nat_mul x (peval_list n x env (pmul_list n p q))))
          by peval_padd_list n x env (pscale n a q)
               (cons. (pzero n) (pmul_list n p q))
      = nat_add (nat_mul A Q) (nat_add zero. (nat_mul x (nat_mul P Q)))
          by refl nat_add (peval_pscale n x env a q)
               (refl nat_add (peval_pzero n env)
                  (refl (nat_mul x) (peval_pmul_list n x env p q)))
      = nat_add (nat_mul A Q) (nat_mul (nat_mul x P) Q)
          by refl (nat_add (nat_mul A Q))
               (cat Nat (nat_add zero. (nat_mul x (nat_mul P Q)))
                  (nat_mul x (nat_mul P Q)) (nat_mul (nat_mul x P) Q)
                  (nat_add_zero_left (nat_mul x (nat_mul P Q)))
                  (inv Nat (nat_mul (nat_mul x P) Q)
                     (nat_mul x (nat_mul P Q)) (nat_mul_assoc x P Q)))
      = nat_mul (nat_add A (nat_mul x P)) Q
          by ← nat_mul_add_right A (nat_mul x P) Q ∎]

and peval_pscale (n : Nat) (x : Nat) (env : Env n) (a : Poly n)
  (q : List (Poly n))
  : Id Nat (peval_list n x env (pscale n a q))
      (nat_mul (peval n env a) (peval_list n x env q))
  ≔ match q [
| nil. ↦ zero.
| cons. b q ↦
    let A ≔ peval n env a in
    let B ≔ peval n env b in
    let Q ≔ peval_list n x env q in
    calc
      nat_add (peval n env (pmul n a b))
        (nat_mul x (peval_list n x env (pscale n a q)))
      = nat_add (nat_mul A B) (nat_mul x (nat_mul A Q))
          by refl nat_add (peval_pmul n env a b)
               (refl (nat_mul x) (peval_pscale n x env a q))
      = nat_add (nat_mul A B) (nat_mul A (nat_mul x Q))
          by refl (nat_add (nat_mul A B))
               (calc
                  nat_mul x (nat_mul A Q)
                  = nat_mul (nat_mul x A) Q
                      by ← nat_mul_assoc x A Q
                  = nat_mul (nat_mul A x) Q
                      by refl (y ↦ nat_mul y Q) (nat_mul_comm x A)
                  = nat_mul A (nat_mul x Q)
                      by nat_mul_assoc A x Q ∎)
      = nat_mul A (nat_add B (nat_mul x Q))
          by ← nat_mul_add_left A B (nat_mul x Q) ∎]

def pzero_sound (n : Nat) (env : Env n) (p : Poly n)
  (h : Id Bool (pzero_test n p) true.)
  : Id Nat (peval n env p) zero.
  ≔ match n [
| zero. ↦ nat_eqb_sound p zero. h
| suc. n ↦ pzero_list_sound n (env .fst) (env .snd) p h]

and pzero_list_sound (n : Nat) (x : Nat) (env : Env n) (p : List (Poly n))
  (h : Id Bool (pzero_list n p) true.)
  : Id Nat (peval_list n x env p) zero.
  ≔ match p [
| nil. ↦ zero.
| cons. a p ↦
    refl nat_add
      (pzero_sound n env a (band_fst (pzero_test n a) (pzero_list n p) h))
      (refl (nat_mul x)
         (pzero_list_sound n x env p
            (band_snd (pzero_test n a) (pzero_list n p) h)))]

def peq_sound (n : Nat) (env : Env n) (p q : Poly n)
  (h : Id Bool (peq n p q) true.)
  : Id Nat (peval n env p) (peval n env q)
  ≔ match n [
| zero. ↦ nat_eqb_sound p q h
| suc. n ↦ peq_list_sound n (env .fst) (env .snd) p q h]

and peq_list_sound (n : Nat) (x : Nat) (env : Env n) (p q : List (Poly n))
  (h : Id Bool (peq_list n p q) true.)
  : Id Nat (peval_list n x env p) (peval_list n x env q)
  ≔ match p [
| nil. ↦
    inv Nat (peval_list n x env q) zero. (pzero_list_sound n x env q h)
| cons. a p ↦ match q [
  | nil. ↦ pzero_list_sound n x env (cons. a p) h
  | cons. b q ↦
      refl nat_add
        (peq_sound n env a b (band_fst (peq n a b) (peq_list n p q) h))
        (refl (nat_mul x)
           (peq_list_sound n x env p q
              (band_snd (peq n a b) (peq_list n p q) h)))]]

{` Expressions and the decision procedure. `}
def Expr (n : Nat) : Type ≔ data [
| var. (_ : Fin n)
| lit. (_ : Nat)
| add. (_ : Expr n) (_ : Expr n)
| mul. (_ : Expr n) (_ : Expr n) ]

def eeval (n : Nat) (env : Env n) (e : Expr n) : Nat ≔ match e [
| var. i ↦ lookup n env i
| lit. c ↦ c
| add. e f ↦ nat_add (eeval n env e) (eeval n env f)
| mul. e f ↦ nat_mul (eeval n env e) (eeval n env f)]

def norm (n : Nat) (e : Expr n) : Poly n ≔ match e [
| var. i ↦ pvar n i
| lit. c ↦ pconst n c
| add. e f ↦ padd n (norm n e) (norm n f)
| mul. e f ↦ pmul n (norm n e) (norm n f)]

def norm_sound (n : Nat) (env : Env n) (e : Expr n)
  : Id Nat (peval n env (norm n e)) (eeval n env e)
  ≔ match e [
| var. i ↦ peval_pvar n env i
| lit. c ↦ peval_pconst n env c
| add. e f ↦
    cat Nat (peval n env (padd n (norm n e) (norm n f)))
      (nat_add (peval n env (norm n e)) (peval n env (norm n f)))
      (nat_add (eeval n env e) (eeval n env f))
      (peval_padd n env (norm n e) (norm n f))
      (refl nat_add (norm_sound n env e) (norm_sound n env f))
| mul. e f ↦
    cat Nat (peval n env (pmul n (norm n e) (norm n f)))
      (nat_mul (peval n env (norm n e)) (peval n env (norm n f)))
      (nat_mul (eeval n env e) (eeval n env f))
      (peval_pmul n env (norm n e) (norm n f))
      (refl nat_mul (norm_sound n env e) (norm_sound n env f))]

def poly_eq (n : Nat) (e f : Expr n)
  (h : Id Bool (peq n (norm n e) (norm n f)) true.) (env : Env n)
  : Id Nat (eeval n env e) (eeval n env f)
  ≔ cat Nat (eeval n env e) (peval n env (norm n e)) (eeval n env f)
      (inv Nat (peval n env (norm n e)) (eeval n env e)
         (norm_sound n env e))
      (cat Nat (peval n env (norm n e)) (peval n env (norm n f))
         (eeval n env f) (peq_sound n env (norm n e) (norm n f) h)
         (norm_sound n env f))

{` An example: (x + y)² = x² + 2 x y + y². `}
def square_of_sum (x y : Nat)
  : Id Nat (nat_mul (nat_add x y) (nat_add x y))
      (nat_add (nat_add (nat_mul x x) (nat_mul 2 (nat_mul x y)))
         (nat_mul y y))
  ≔ poly_eq 2
      (mul. (add. (var. none.) (var. (some. none.)))
         (add. (var. none.) (var. (some. none.))))
      (add.
         (add. (mul. (var. none.) (var. none.))
            (mul. (lit. 2) (mul. (var. none.) (var. (some. none.)))))
         (mul. (var. (some. none.)) (var. (some. none.)))) true.
      (x, (y, ()))
