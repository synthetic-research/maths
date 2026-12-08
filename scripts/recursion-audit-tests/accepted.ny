{` Definitions that terminate, are productive, or are strictly positive,
in forms that python3 scripts/recursion-audit.py --test requires the
script to accept. Nothing imports this file, and CI does not check it. `}

import "../../lib/prelude"
import "../../lib/nat"
import "../../lib/stream"
import "helpers"

{` Parentheses in patterns, and suc. k from suc. (suc. k), as in fib. `}

def half (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. (zero.) ↦ zero.
| suc. (suc. k) ↦ suc. (half k)]

def fib_nested (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ match m [
  | zero. ↦ 1
  | suc. k ↦ nat_add (fib_nested (suc. k)) (fib_nested k)]]

def fib_paren (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. (zero.) ↦ 1
| (suc. (suc. (k))) ↦ nat_add (fib_paren (suc. k)) (fib_paren k)]

{` Arguments that change places, and Ackermann's function, which no
single parameter bounds. `}

def swap (m n : Nat) : Nat ≔ match m [ zero. ↦ zero. | suc. k ↦ swap n k ]

def swap_both (m n : Nat) : Nat ≔ match m [
| zero. ↦ zero.
| suc. k ↦ match n [ zero. ↦ zero. | suc. j ↦ swap_both j k ]]

def ack (m n : Nat) : Nat ≔ match m [
| zero. ↦ suc. n
| suc. k ↦ match n [ zero. ↦ ack k 1 | suc. j ↦ ack k (ack (suc. k) j) ]]

{` Names rebound to something smaller, and a call inside a function. `}

def shadow_ok (n m : Nat) : Nat ≔ match m [
| zero. ↦ n
| suc. n ↦ shadow_ok n n]

def let_ok (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦
    let n ≔ m in
    let_ok n]

def closure_ok (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ apply_nat (k ↦ closure_ok m) n]

{` Definitions that call each other. `}

def is_even (n : Nat) : Bool ≔ match n [
| zero. ↦ true.
| suc. m ↦ is_odd m]

and is_odd (n : Nat) : Bool ≔ match n [
| zero. ↦ false.
| suc. m ↦ is_even m]

def walk_a (n : Nat) : Nat ≔ walk_b n

and walk_b (n : Nat) : Nat ≔ match n [ zero. ↦ zero. | suc. m ↦ walk_a m ]

{` Productive streams: a guarded call, an unguarded call to a definition
whose field calls back, and calls at the head that make a parameter
smaller before a field is reached. `}

def from (n : Nat) : Stream Nat ≔ [ .head ↦ n | .tail ↦ from (suc. n) ]

def evens (n : Nat) : Stream Nat ≔ evens_from n

and evens_from (n : Nat) : Stream Nat ≔ [
| .head ↦ n
| .tail ↦ evens (suc. (suc. n))]

def count_down (n : Nat) : Stream Nat ≔ match n [
| zero. ↦ [ .head ↦ zero. | .tail ↦ count_down 3 ]
| suc. (k) ↦ count_down k]

{` Strictly positive datatypes, and recursion on one. `}

def Tree : Type ≔ data [ leaf. | node. (_ : Tree) (_ : Tree) ]

def size (t : Tree) : Nat ≔ match t [
| leaf. ↦ 1
| node. l r ↦ nat_add (size l) (size r)]

def Bin (A : Type) : Type ≔ data [
| tip. (_ : A)
| bin. (_ : Bin A) (_ : Bin A) ]

def Pairs (A : Type) : Type ≔ codata [
| _ .left : A
| _ .right : A
| _ .next : Pairs A ]

def Even : Nat → Type ≔ data [
| even_zero. : Even zero.
| even_suc. (n : Nat) (_ : Even n) : Even (suc. (suc. n))
| even_add. (m n : Nat) (_ : Even (suc. (suc. m))) (_ : Even n)
  : Even (nat_add (suc. (suc. m)) n) ]
