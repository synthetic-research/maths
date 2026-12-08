{` Streams, the codatatype of infinite sequences. In the default mode an
identification of two streams is, by definition, a stream of
identifications of their entries: a bisimulation. Bisimulations are
built by comatching and corecursion, and they are equalities, with no
axiom. stream_ext uses this: streams with the same finite prefixes are
equal. `}

import "prelude"
import "id"
import "nat"
import "list"

def Stream (A : Type) : Type ≔ codata [ _ .head : A | _ .tail : Stream A ]

{` The first k entries, and the entry at position k. `}
def take (A : Type) (k : Nat) (w : Stream A) : List A ≔ match k [
| zero. ↦ nil.
| suc. k ↦ cons. (w .head) (take A k (w .tail))]

def nth (A : Type) (w : Stream A) (k : Nat) : A ≔ match k [
| zero. ↦ w .head
| suc. k ↦ nth A (w .tail) k]

{` A prefix of a prefix is a prefix. `}
def take_take (A : Type) (k m : Nat) (w : Stream A) (h : Le k m)
  : Id (List A) (list_take A k (take A m w)) (take A k w)
  ≔ match k [
| zero. ↦ nil.
| suc. k ↦ match m [
  | zero. ↦ match h [ ]
  | suc. m ↦ cons. (refl (w .head)) (take_take A k m (w .tail) h)]]

{` Streams that agree on every finite prefix are equal. The heads agree
by the prefixes of length one; the tails agree on every prefix because
the streams agree on every longer one. The corecursive call is the whole
value of the field tail, so the definition is guarded. `}
def stream_ext (A : Type) (v w : Stream A)
  (h : (k : Nat) → Id (List A) (take A k v) (take A k w))
  : Id (Stream A) v w
  ≔ [
| .head ↦ ap (list_head A (v .head)) (h 1)
| .tail ↦
    stream_ext A (v .tail) (w .tail) (k ↦ ap (list_tail A) (h (suc. k)))]
