{` Mistakes that Narya 900e3a0 accepts, with the flags that CI uses: each
group of definitions here fails to terminate, fails to be productive, or
defines a datatype that is not strictly positive. python3
scripts/recursion-audit.py --test requires the script to print every
recursive group and every datatype in this file for reading by hand.
Nothing imports this file, and CI does not check it. `}

import "../../lib/prelude"
import "../../lib/nat"
import "../../lib/list"
import "../../lib/stream"
import "helpers"

{` The eleven tests the script was first run on: a call on the same or a
larger argument, directly, through a let, a lambda or a definition used
as a value, and streams with an unguarded call. `}

def boom : Empty ≔ boom

def same (n : Nat) : Nat ≔ same n

def rebuild (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ rebuild (suc. m)]

def ping (n : Nat) : Nat ≔ pong n

and pong (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ ping (suc. m)]

def grow (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ grow (suc. n)]

def via_let (n : Nat) : Nat ≔ let k ≔ n in via_let k

def via_lambda (n : Nat) : Nat ≔ apply_nat (k ↦ via_lambda k) n

def as_value (n : Nat) : Nat ≔ apply_nat via_value n

and via_value (n : Nat) : Nat ≔ as_value n

def ones : Stream Nat ≔ ones

def nested (n : Nat) : Stream Nat ≔ [ .head ↦ n | .tail ↦ tl (nested n) ]

def loop_head (n : Nat) : Stream Nat ≔ loop_head2 n

and loop_head2 (n : Nat) : Stream Nat ≔ match n [
| zero. ↦ [ .head ↦ n | .tail ↦ loop_head n ]
| suc. m ↦ loop_head (suc. m)]

{` Parentheses in a pattern only group: in each of these k is the
predecessor of n, and the call passes n itself. The script accepted all
five while it counted parentheses as constructors. `}

def loop_paren (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. (k) ↦ loop_paren (suc. k)]

def loop_outer (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| (suc. k) ↦ loop_outer (suc. k)]

def loop_double (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. ((k)) ↦ loop_double (suc. k)]

def tick (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. (k) ↦ tock (suc. k)]

and tock (n : Nat) : Nat ≔ tick n

def head_paren (n : Nat) : Stream Nat ≔ match n [
| zero. ↦ [ .head ↦ zero. | .tail ↦ head_paren zero. ]
| suc. (k) ↦ head_paren (suc. k)]

{` Arguments rebuilt from what a match took apart. `}

def rebuild_two (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ match m [ zero. ↦ zero. | suc. k ↦ rebuild_two (suc. (suc. k)) ]]

def rebuild_let (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦
    let k : Nat ≔ (suc. m) in
    rebuild_let k]

def rebuild_list (u : List Nat) : Nat ≔ match u [
| nil. ↦ zero.
| cons. x v ↦ rebuild_list (cons. x v)]

{` A name rebound to something no smaller. `}

def shadow_let (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦
    let m ≔ n in
    shadow_let m]

def shadow_pattern (n m : Nat) : Nat ≔ match m [
| zero. ↦ zero.
| suc. n ↦ shadow_pattern n m]

def shadow_lambda (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦ apply_nat (m ↦ shadow_lambda m) n]

def shadow_match_lambda (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. m ↦
    apply_nat [ zero. ↦ zero. | suc. m ↦ shadow_match_lambda (suc. m) ] n]

{` Definitions that call each other, where a cycle gains what another
step loses. `}

def up (n : Nat) : Nat ≔ down (suc. n)

and down (n : Nat) : Nat ≔ match n [ zero. ↦ zero. | suc. m ↦ up m ]

def first (n : Nat) : Nat ≔ match n [ zero. ↦ zero. | suc. m ↦ second m ]

and second (n : Nat) : Nat ≔ third n

and third (n : Nat) : Nat ≔ first (suc. n)

{` A stream with one guarded call and one under a function: its head
asks for its own head. `}

def head_loop (n : Nat) : Stream Nat ≔ [
| .head ↦ hd (tl (head_loop n))
| .tail ↦ head_loop n]

{` Datatypes that occur in their own constructors to the left of an
arrow: directly, under several negations, through a definition whose
name begins with theirs (Not No), through a definition made together
with them, or inside an argument of their own. `}

def Bad : Type ≔ data [ bad. (_ : Bad → Empty) ]

def No : Type ≔ data [ no. (_ : Not No) ]

def Deep : Type ≔ data [ deep. (_ : Not (Not (Not Deep))) ]

def Obs : Type ≔ codata [ _ .app : Obs → Empty ]

def Hidden : Type ≔ data [ hidden. (_ : HiddenNeg) ]

and HiddenNeg : Type ≔ Hidden → Empty

def Left : Type ≔ data [ left. (_ : Right → Empty) ]

and Right : Type ≔ data [ right. (_ : Left) ]

def Twice (A : Type) : Type ≔ data [ twice. (_ : Twice (Not (Twice A))) ]
