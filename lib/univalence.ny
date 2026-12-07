{` SPDX-License-Identifier: GPL-3.0-or-later

This file is adapted from Narya's univalence example by Michael Shulman,
test/black/hott.t/univalence.ny of github.com/gwaithimirdain/narya at
commit 900e3a04, and like its source it is distributed under the GNU
General Public License, version 3 or later; see
LICENSES/GPL-3.0-or-later.txt. Modified on 2026-12-07: it uses this
library's names and its types Pair and Contr, the backward half of
one_to_one_id is the forward half for the transposed relation rather than
a mirrored copy, and the computation rules for transport are added. `}

{` Computational univalence. In Narya's default mode an identification of
types Id Type A B is built with the primitive glue from a relation
R : A → B → Type together with a proof that R is a bisimulation. A
one-to-one correspondence, a relation whose fibres in both directions are
contractible, is a bisimulation, so it gives an identification of types.
Transport along that identification computes: forwards it is the centre
of the forward fibre, backwards the centre of the backward fibre. `}

import "prelude"
import "id"

def Rel (A B : Type) : Type ≔ A → B → Type

{` Every element of A has a contractible fibre of partners in B. `}
def RightContr (A B : Type) (R : Rel A B) : Type
  ≔ (a : A) → Contr (Pair B (b ↦ R a b))

def OneToOne (A B : Type) (R : Rel A B) : Type ≔ sig (
  right : RightContr A B R,
  left : RightContr B A (b a ↦ R a b) )

{` Contractible fibres at both ends of an identification of relations give
contractible fibres of the relation between identifications. The centre
over a2 is the identification of the two end centres, transported back
along the contractions of the two ends; the contraction is a filler of
the square that the identification of the two contractions provides. `}
def right_contr_id (A0 A1 : Type) (A2 : Id Type A0 A1) (B0 B1 : Type)
  (B2 : Id Type B0 B1) (R0 : Rel A0 B0) (R1 : Rel A1 B1)
  (R2 : refl Rel A2 B2 R0 R1) (c0 : RightContr A0 B0 R0)
  (c1 : RightContr A1 B1 R1) (c2 : refl RightContr A2 B2 R2 c0 c1)
  (a0 : A0) (a1 : A1) (b0 : B0) (b1 : B1) (r0 : R0 a0 b0) (r1 : R1 a1 b1)
  : RightContr (A2 a0 a1) (B2 b0 b1) (a2 b2 ↦ R2 a2 b2 r0 r1)
  ≔ a2 ↦
  let Fib : (y0 : B0) (y1 : B1) → R0 a0 y0 → R1 a1 y1 → Type
    ≔ y0 y1 s0 s1 ↦ Pair (B2 y0 y1) (y2 ↦ R2 a2 y2 s0 s1) in
  let centre0 ≔ c0 a0 .centre in
  let centre1 ≔ c1 a1 .centre in
  let centre2
    : Fib (centre0 .fst) (centre1 .fst) (centre0 .snd) (centre1 .snd) ≔ (
    c2 a2 .centre .fst,
    c2 a2 .centre .snd) in
  let to0 ≔ c0 a0 .contract (b0, r0) in
  let to1 ≔ c1 a1 .contract (b1, r1) in
  let along ≔ refl Fib (to0 .fst) (to1 .fst) (to0 .snd) (to1 .snd) in
  (along .trl centre2,
   v ↦
     let square ≔ c2 a2 .contract {(b0, r0)} {(b1, r1)} (v .fst, v .snd) in
     Fib⁽ᵉᵉ⁾ (sym (refl (to0 .fst))) (sym (refl (to1 .fst)))
         (sym (refl (to0 .snd))) (sym (refl (to1 .snd))) {v} {centre2}
         (sym square .fst, sym square .snd) (along .liftl centre2)
       .trl (refl centre2))

{` The backward half is the forward half for the transposed relation. `}
def one_to_one_id (A0 A1 : Type) (A2 : Id Type A0 A1) (B0 B1 : Type)
  (B2 : Id Type B0 B1) (R0 : Rel A0 B0) (R1 : Rel A1 B1)
  (R2 : refl Rel A2 B2 R0 R1) (e0 : OneToOne A0 B0 R0)
  (e1 : OneToOne A1 B1 R1) (e2 : refl OneToOne A2 B2 R2 e0 e1) (a0 : A0)
  (a1 : A1) (b0 : B0) (b1 : B1) (r0 : R0 a0 b0) (r1 : R1 a1 b1)
  : OneToOne (A2 a0 a1) (B2 b0 b1) (a2 b2 ↦ R2 a2 b2 r0 r1)
  ≔ (
  right ≔
    right_contr_id A0 A1 A2 B0 B1 B2 R0 R1 R2 (e0 .right) (e1 .right)
      (e2 .right) a0 a1 b0 b1 r0 r1,
  left ≔
    right_contr_id B0 B1 B2 A0 A1 A2 (b a ↦ R0 a b) (b a ↦ R1 a b)
      (b ⤇ a ⤇ R2 a b) (e0 .left) (e1 .left) (e2 .left) b0 b1 a0 a1 r0 r1)

{` A one-to-one correspondence is a bisimulation. The field id is
corecursive, and the corecursive call is the whole value of that field,
so the definition is guarded. `}
def bisim_from_one_to_one (A B : Type) (R : Rel A B) (e : OneToOne A B R)
  : isBisim A B R
  ≔ [
| .trr ↦ a ↦ e .right a .centre .fst
| .liftr ↦ a ↦ e .right a .centre .snd
| .trl ↦ b ↦ e .left b .centre .fst
| .liftl ↦ b ↦ e .left b .centre .snd
| .id.e ↦ a0 b0 r0 a1 b1 r1 ↦
    bisim_from_one_to_one (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1)
      (one_to_one_id A.0 A.1 A.2 B.0 B.1 B.2 R.0 R.1 R.2 e.0 e.1 e.2 a0 a1
         b0 b1 r0 r1)]

def ua_from_one_to_one (A B : Type) (R : Rel A B) (e : OneToOne A B R)
  : Id Type A B
  ≔ glue A B R (bisim_from_one_to_one A B R e)

{` Transport along ua_from_one_to_one computes to the centres. `}
def trr_ua_from_one_to_one (A B : Type) (R : Rel A B) (e : OneToOne A B R)
  (a : A)
  : Id B (ua_from_one_to_one A B R e .trr a) (e .right a .centre .fst)
  ≔ refl _

def trl_ua_from_one_to_one (A B : Type) (R : Rel A B) (e : OneToOne A B R)
  (b : B)
  : Id A (ua_from_one_to_one A B R e .trl b) (e .left b .centre .fst)
  ≔ refl _

{` Based identifications form a contractible type. `}
def contr_based (A : Type) (a : A) : Contr (Pair A (x ↦ Id A a x)) ≔ (
  centre ≔ (a, refl a),
  contract ≔ v ↦
    let Back : A → Type ≔ x ↦ Id A x a in
    (refl Back (v .snd) .trr (refl a),
     sym (refl Back (v .snd) .liftr (refl a))))

{` Univalence for a function with contractible fibres, that is an
equivalence: transport forwards is the function itself. `}
def ua (A B : Type) (f : A → B) (h : (b : B) → Contr (Fibre A B f b))
  : Id Type A B
  ≔ ua_from_one_to_one A B (a b ↦ Id B (f a) b)
      (right ≔ a ↦ contr_based B (f a), left ≔ h)

def trr_ua (A B : Type) (f : A → B) (h : (b : B) → Contr (Fibre A B f b))
  (a : A)
  : Id B (ua A B f h .trr a) (f a)
  ≔ refl _

def trl_ua (A B : Type) (f : A → B) (h : (b : B) → Contr (Fibre A B f b))
  (b : B)
  : Id A (ua A B f h .trl b) (h b .centre .fst)
  ≔ refl _
