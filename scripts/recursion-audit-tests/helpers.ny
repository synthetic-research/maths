{` Helpers for the tests of scripts/recursion-audit.py. None of them
refers to itself. `}

import "../../lib/prelude"
import "../../lib/nat"
import "../../lib/stream"

def apply_nat (f : Nat → Nat) (n : Nat) : Nat ≔ f n

def hd (w : Stream Nat) : Nat ≔ w .head

def tl (w : Stream Nat) : Stream Nat ≔ w .tail
