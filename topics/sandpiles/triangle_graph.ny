{` The triangle as an instance of the general files.

chip_firing.ny, stabilisation.ny and critical_group.ny treat any finite
graph with a sink and import nothing about the triangle; this file
compares them with triangle.ny and triangle_cokernel.ny. The triangle is
the complete graph on two vertices and the sink. Under the
correspondence below, a move of the triangle is blocked exactly when its
vertex cannot topple in the instance, and is otherwise that toppling;
legality and stability agree, and so do the endpoints of legal words;
and the stabilisation map of stabilisation.ny is the closed-form
stabiliser of triangle_cokernel.ny. The legal sequences that stabilise a
configuration need not form a proposition, unlike its least stabilising
vectors. Two configurations lie in the same class of chip_firing.ny
exactly when they have the same residue in ℤ/3, and for this graph the
quotient by the relation is constructed: ℤ/3 with the residue has its
universal property. The triangle's recurrence, IsRecurrent of
triangle_cokernel.ny, and the accessibility of critical_group.ny have
maps both ways, so IsRecurrent has maps both ways to the proposition
Recurrent. The recurrent configurations of critical_group.ny form a
group isomorphic to ℤ/3, as both are the quotient by the relation.

Every recursion is structural, on a word. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/group"
import "../../lib/zmod"
import "chip_firing"
import "stabilisation"
import "critical_group"
import "triangle" | renaming . tri
import "triangle_cokernel" | renaming . tri

{` The triangle of triangle.ny and triangle_cokernel.ny is an instance: it
is the complete graph on two vertices and the sink. Its vertices A and B
are vertex_a and vertex_b, and a configuration pile. a b is the vector
chips_of (pile. a b). Under this correspondence a move fire_a or fire_b
is blocked exactly when its vertex cannot topple in the instance, and is
otherwise that toppling; legality and stability agree, and so do the
endpoints of legal words; and two configurations lie in the same class
exactly when they have the same residue in ℤ/3. `}
def triangle_graph : Graph 2 ≔ complete_graph 2

def vertex_a : Fin 2 ≔ none.

def vertex_b : Fin 2 ≔ some. none.

def chips_of (c : tri.Config) (k : Fin 2) : Nat ≔ match c [
| pile. a b ↦ match k [
  | none. ↦ a
  | some. none. ↦ b
  | some. (some. e) ↦ match e [ ]]]

def pile_of (x : Config 2) : tri.Config ≔ pile. (x vertex_a) (x vertex_b)

def pile_of_chips_of (c : tri.Config)
  : Id tri.Config (pile_of (chips_of c)) c
  ≔ match c [ pile. a b ↦ refl _ ]

def chips_of_pile_of (x : Config 2)
  : Id (Config 2) (chips_of (pile_of x)) x
  ≔ funext (Fin 2) Nat (chips_of (pile_of x)) x
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

{` One toppling. A blocked move of triangle.ny is an illegal toppling, and
a move to d is a legal toppling with result chips_of d. `}
def tri_vertex (v : tri.Vertex) : Fin 2 ≔ match v [
| va. ↦ vertex_a
| vb. ↦ vertex_b]

def topple_a_agrees (a b : Nat)
  : Id (Config 2)
      (topple 2 triangle_graph vertex_a
         (chips_of (pile. (suc. (suc. a)) b)))
      (chips_of (pile. a (suc. b)))
  ≔ funext (Fin 2) Nat
      (topple 2 triangle_graph vertex_a
         (chips_of (pile. (suc. (suc. a)) b)))
      (chips_of (pile. a (suc. b)))
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def topple_b_agrees (a b : Nat)
  : Id (Config 2)
      (topple 2 triangle_graph vertex_b
         (chips_of (pile. a (suc. (suc. b)))))
      (chips_of (pile. (suc. a) b))
  ≔ funext (Fin 2) Nat
      (topple 2 triangle_graph vertex_b
         (chips_of (pile. a (suc. (suc. b)))))
      (chips_of (pile. (suc. a) b))
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def Agrees (v : tri.Vertex) (c : tri.Config) (m : tri.Move) : Type
  ≔ match m [
| blocked. ↦ Not (CanTopple 2 triangle_graph (chips_of c) (tri_vertex v))
| moved. d ↦
    Prod (CanTopple 2 triangle_graph (chips_of c) (tri_vertex v))
      (Id (Config 2) (topple 2 triangle_graph (tri_vertex v) (chips_of c))
         (chips_of d))]

def fire_agrees (v : tri.Vertex) (c : tri.Config)
  : Agrees v c (tri.fire v c)
  ≔ match v, c [
| va., pile. zero. _ ↦ h ↦ h
| va., pile. (suc. zero.) _ ↦ h ↦ h
| va., pile. (suc. (suc. a)) b ↦ ((), topple_a_agrees a b)
| vb., pile. _ zero. ↦ h ↦ h
| vb., pile. _ (suc. zero.) ↦ h ↦ h
| vb., pile. a (suc. (suc. b)) ↦ ((), topple_b_agrees a b)]

{` Toppling sequences. A word of triangle_cokernel.ny is legal exactly
when its image is legal in the instance, and then the endpoints agree. `}
def tri_word (w : tri.Word) : List (Fin 2) ≔ match w [
| nil. ↦ nil.
| cons. v w ↦ cons. (tri_vertex v) (tri_word w)]

def legal_from_tri_legal (c : tri.Config) (w : tri.Word)
  (l : tri.Legal c w)
  : Legal 2 triangle_graph (chips_of c) (tri_word w)
  ≔ match w [
| nil. ↦ ()
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦ (
      (),
      legal_from_id 2 triangle_graph (chips_of (pile. a (suc. b)))
        (topple 2 triangle_graph vertex_a
           (chips_of (pile. (suc. (suc. a)) b))) (tri_word w)
        (inv (Config 2)
           (topple 2 triangle_graph vertex_a
              (chips_of (pile. (suc. (suc. a)) b)))
           (chips_of (pile. a (suc. b))) (topple_a_agrees a b))
        (legal_from_tri_legal (pile. a (suc. b)) w l))
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦ (
      (),
      legal_from_id 2 triangle_graph (chips_of (pile. (suc. a) b))
        (topple 2 triangle_graph vertex_b
           (chips_of (pile. a (suc. (suc. b))))) (tri_word w)
        (inv (Config 2)
           (topple 2 triangle_graph vertex_b
              (chips_of (pile. a (suc. (suc. b)))))
           (chips_of (pile. (suc. a) b)) (topple_b_agrees a b))
        (legal_from_tri_legal (pile. (suc. a) b) w l))]]

def tri_legal_from_legal (c : tri.Config) (w : tri.Word)
  (l : Legal 2 triangle_graph (chips_of c) (tri_word w))
  : tri.Legal c w
  ≔ match w [
| nil. ↦ ()
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l .fst [ ]
  | va., pile. (suc. zero.) _ ↦ match l .fst [ ]
  | va., pile. (suc. (suc. a)) b ↦
      tri_legal_from_legal (pile. a (suc. b)) w
        (legal_from_id 2 triangle_graph
           (topple 2 triangle_graph vertex_a
              (chips_of (pile. (suc. (suc. a)) b)))
           (chips_of (pile. a (suc. b))) (tri_word w) (topple_a_agrees a b)
           (l .snd))
  | vb., pile. _ zero. ↦ match l .fst [ ]
  | vb., pile. _ (suc. zero.) ↦ match l .fst [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      tri_legal_from_legal (pile. (suc. a) b) w
        (legal_from_id 2 triangle_graph
           (topple 2 triangle_graph vertex_b
              (chips_of (pile. a (suc. (suc. b)))))
           (chips_of (pile. (suc. a) b)) (tri_word w) (topple_b_agrees a b)
           (l .snd))]]

def endpoint_from_tri_legal (c : tri.Config) (w : tri.Word)
  (l : tri.Legal c w)
  : Id (Config 2) (endpoint 2 triangle_graph (chips_of c) (tri_word w))
      (chips_of (tri.endpoint c w))
  ≔ match w [
| nil. ↦ refl _
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦
      cat (Config 2)
        (endpoint 2 triangle_graph
           (topple 2 triangle_graph vertex_a
              (chips_of (pile. (suc. (suc. a)) b))) (tri_word w))
        (endpoint 2 triangle_graph (chips_of (pile. a (suc. b)))
           (tri_word w)) (chips_of (tri.endpoint (pile. a (suc. b)) w))
        (ap (x ↦ endpoint 2 triangle_graph x (tri_word w))
           (topple_a_agrees a b))
        (endpoint_from_tri_legal (pile. a (suc. b)) w l)
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      cat (Config 2)
        (endpoint 2 triangle_graph
           (topple 2 triangle_graph vertex_b
              (chips_of (pile. a (suc. (suc. b))))) (tri_word w))
        (endpoint 2 triangle_graph (chips_of (pile. (suc. a) b))
           (tri_word w)) (chips_of (tri.endpoint (pile. (suc. a) b) w))
        (ap (x ↦ endpoint 2 triangle_graph x (tri_word w))
           (topple_b_agrees a b))
        (endpoint_from_tri_legal (pile. (suc. a) b) w l)]]

def stable_from_tri_stable (c : tri.Config) (h : tri.Stable c)
  : Stable 2 triangle_graph (chips_of c)
  ≔ i t ↦ match i [
| none. ↦ h va. (tri_legal_from_legal c (cons. va. nil.) (t, ()))
| some. none. ↦ h vb. (tri_legal_from_legal c (cons. vb. nil.) (t, ()))
| some. (some. e) ↦ match e [ ]]

def tri_stable_from_stable (c : tri.Config)
  (h : Stable 2 triangle_graph (chips_of c))
  : tri.Stable c
  ≔ v l ↦ match v [
| va. ↦ h vertex_a (legal_from_tri_legal c (cons. va. nil.) l .fst)
| vb. ↦ h vertex_b (legal_from_tri_legal c (cons. vb. nil.) l .fst)]

{` The stabilisation map of stabilisation.ny is the closed-form
stabiliser of triangle_cokernel.ny, for every configuration. `}
def triangle_reachable : SinkReachable 2 triangle_graph
  ≔ complete_graph_reachable 2

def stab_triangle (c : tri.Config)
  : Id (Config 2) (stab 2 triangle_graph triangle_reachable (chips_of c))
      (chips_of (tri.stab c))
  ≔
  let w : tri.Word ≔ tri.stab_word c in
  let l : Legal 2 triangle_graph (chips_of c) (tri_word w)
    ≔ legal_from_tri_legal c w (tri.legal_stab_word c) in
  let e
    : Id (Config 2) (endpoint 2 triangle_graph (chips_of c) (tri_word w))
        (chips_of (tri.endpoint c w))
    ≔ endpoint_from_tri_legal c w (tri.legal_stab_word c) in
  let h
    : Stable 2 triangle_graph
        (endpoint 2 triangle_graph (chips_of c) (tri_word w))
    ≔ tr (Config 2) (Stable 2 triangle_graph) (chips_of (tri.endpoint c w))
        (endpoint 2 triangle_graph (chips_of c) (tri_word w))
        (inv (Config 2)
           (endpoint 2 triangle_graph (chips_of c) (tri_word w))
           (chips_of (tri.endpoint c w)) e)
        (stable_from_tri_stable (tri.endpoint c w)
           (tri.stable_endpoint_stab_word c)) in
  calc
    stab 2 triangle_graph triangle_reachable (chips_of c)
    = endpoint 2 triangle_graph (chips_of c) (tri_word w)
        by ← stab_from_legal_stable 2 triangle_graph triangle_reachable
               (chips_of c) (tri_word w) l h
    = chips_of (tri.endpoint c w)
        by e
    = chips_of (tri.stab c)
        by ap chips_of (tri.endpoint_stab_word c) ∎

{` Different orders of toppling can give different stabilisations, so
their type need not be a proposition, unlike Odometer in
stabilisation.ny: from two grains at each vertex, toppling A then B and
toppling B then A both end with one grain at each vertex. `}
def first_vertex (w : List (Fin 2)) : Fin 2 ≔ match w [
| nil. ↦ vertex_a
| cons. i _ ↦ i]

def no_stabilisation_is_prop
  (p : IsProp (Stabilisation 2 triangle_graph (chips_of (pile. 2 2))))
  : Empty
  ≔ no_none_eq_some (Fin 1) none.
      (ap first_vertex
         (p
            (cons. vertex_a (cons. vertex_b nil.),
             (((), ((), ())),
              i h ↦ match i [
              | none. ↦ match h [ ]
              | some. none. ↦ match h [ ]
              | some. (some. e) ↦ match e [ ]]))
            (cons. vertex_b (cons. vertex_a nil.),
             (((), ((), ())),
              i h ↦ match i [
              | none. ↦ match h [ ]
              | some. none. ↦ match h [ ]
              | some. (some. e) ↦ match e [ ]])) .fst))

{` The classes of the instance. Every configuration lies in the class of
its stabilisation, and the empty configuration lies in the class of the
neutral representative pile. 1 1, so configurations with the same residue
lie in the same class. `}
def same_class_stab (c : tri.Config)
  : SameClass 2 triangle_graph (chips_of c) (chips_of (tri.stab c))
  ≔
  let w : tri.Word ≔ tri.stab_word c in
  let l : tri.Legal c w ≔ tri.legal_stab_word c in
  same_class_trans 2 triangle_graph (chips_of c)
    (endpoint 2 triangle_graph (chips_of c) (tri_word w))
    (chips_of (tri.stab c))
    (same_class_from_legal 2 triangle_graph (chips_of c) (tri_word w)
       (legal_from_tri_legal c w l))
    (same_class_from_id 2 triangle_graph
       (endpoint 2 triangle_graph (chips_of c) (tri_word w))
       (chips_of (tri.stab c))
       (cat (Config 2)
          (endpoint 2 triangle_graph (chips_of c) (tri_word w))
          (chips_of (tri.endpoint c w)) (chips_of (tri.stab c))
          (endpoint_from_tri_legal c w l)
          (ap chips_of (tri.endpoint_stab_word c))))

def same_class_empty_neutral
  : SameClass 2 triangle_graph (chips_of (pile. 0 0))
      (chips_of (pile. 1 1))
  ≔ (
  vzero 2,
  (_ ↦ 1,
   funext (Fin 2) Nat
     (vadd 2 (chips_of (pile. 0 0))
        (lattice 2 triangle_graph (vzero 2) (_ ↦ 1)))
     (vadd 2 (chips_of (pile. 1 1))
        (lattice 2 triangle_graph (_ ↦ 1) (vzero 2)))
     (k ↦
      match k [
      | none. ↦ refl _
      | some. none. ↦ refl _
      | some. (some. e) ↦ match e [ ]])))

def rep_of (t : tri.Z3) : Config 2
  ≔ chips_of (tri.represent (tri.classify t))

def same_class_stab_rep (c : tri.Config)
  : SameClass 2 triangle_graph (chips_of (tri.stab c))
      (rep_of (tri.residue c))
  ≔ match c [
| pile. zero. zero. ↦ same_class_empty_neutral
| pile. zero. (suc. b) ↦
    same_class_refl 2 triangle_graph
      (rep_of (tri.residue (pile. zero. (suc. b))))
| pile. (suc. a) b ↦
    same_class_refl 2 triangle_graph
      (rep_of (tri.residue (pile. (suc. a) b)))]

def same_class_rep (c : tri.Config)
  : SameClass 2 triangle_graph (chips_of c) (rep_of (tri.residue c))
  ≔ same_class_trans 2 triangle_graph (chips_of c) (chips_of (tri.stab c))
      (rep_of (tri.residue c)) (same_class_stab c) (same_class_stab_rep c)

def same_class_from_residue (c d : tri.Config)
  (p : Id tri.Z3 (tri.residue c) (tri.residue d))
  : SameClass 2 triangle_graph (chips_of c) (chips_of d)
  ≔ same_class_trans 2 triangle_graph (chips_of c) (rep_of (tri.residue c))
      (chips_of d) (same_class_rep c)
      (same_class_trans 2 triangle_graph (rep_of (tri.residue c))
         (rep_of (tri.residue d)) (chips_of d)
         (same_class_from_id 2 triangle_graph (rep_of (tri.residue c))
            (rep_of (tri.residue d)) (ap rep_of p))
         (same_class_sym 2 triangle_graph (chips_of d)
            (rep_of (tri.residue d)) (same_class_rep d)))

{` Conversely the residue is an invariant of the classes. Read off a
vector, it takes the same value on A·u and on D·u for every u, because
the weight a + 2b of each column of Δ is divisible by three. `}
def class_residue (x : Config 2) : tri.Z3 ≔ tri.residue (pile_of x)

def class_residue_add (x y : Config 2)
  : Id tri.Z3 (class_residue (vadd 2 x y))
      (tri.z3_add (class_residue x) (class_residue y))
  ≔ tri.residue_add (pile_of x) (pile_of y)

def z3_laplacian (x y : tri.Z3)
  : Id tri.Z3 (tri.z3_add y (tri.z3_double x))
      (tri.z3_add (tri.z3_add x x) (tri.z3_double (tri.z3_add y y)))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def adj_apply_a (u : Fin 2 → Nat)
  : Id Nat (adj_apply 2 triangle_graph u vertex_a) (u vertex_b)
  ≔ cat Nat (nat_add zero. (nat_add zero. (u vertex_b)))
      (nat_add zero. (u vertex_b)) (u vertex_b)
      (ap (nat_add zero.) (nat_add_zero_left (u vertex_b)))
      (nat_add_zero_left (u vertex_b))

def adj_apply_b (u : Fin 2 → Nat)
  : Id Nat (adj_apply 2 triangle_graph u vertex_b) (u vertex_a)
  ≔ nat_add_zero_left (u vertex_a)

def deg_apply_a (u : Fin 2 → Nat)
  : Id Nat (deg_apply 2 triangle_graph u vertex_a)
      (nat_add (u vertex_a) (u vertex_a))
  ≔ ap (x ↦ nat_add x (u vertex_a)) (nat_add_zero_left (u vertex_a))

def deg_apply_b (u : Fin 2 → Nat)
  : Id Nat (deg_apply 2 triangle_graph u vertex_b)
      (nat_add (u vertex_b) (u vertex_b))
  ≔ ap (x ↦ nat_add x (u vertex_b)) (nat_add_zero_left (u vertex_b))

def class_residue_adj_deg (u : Fin 2 → Nat)
  : Id tri.Z3 (class_residue (adj_apply 2 triangle_graph u))
      (class_residue (deg_apply 2 triangle_graph u))
  ≔ calc
  class_residue (adj_apply 2 triangle_graph u)
  = tri.residue (pile. (u vertex_b) (u vertex_a))
      by ap tri.residue
           (pile. (adj_apply_a u) (adj_apply_b u)
            : Id tri.Config (pile_of (adj_apply 2 triangle_graph u))
                (pile. (u vertex_b) (u vertex_a)))
  = tri.z3_add (tri.z3_add (tri.mod3 (u vertex_a)) (tri.mod3 (u vertex_a)))
      (tri.z3_double
         (tri.z3_add (tri.mod3 (u vertex_b)) (tri.mod3 (u vertex_b))))
      by z3_laplacian (tri.mod3 (u vertex_a)) (tri.mod3 (u vertex_b))
  = tri.residue
      (pile. (nat_add (u vertex_a) (u vertex_a))
         (nat_add (u vertex_b) (u vertex_b)))
      by ← refl tri.z3_add (tri.mod3_add (u vertex_a) (u vertex_a))
             (ap tri.z3_double (tri.mod3_add (u vertex_b) (u vertex_b)))
  = class_residue (deg_apply 2 triangle_graph u)
      by ← ap tri.residue
             (pile. (deg_apply_a u) (deg_apply_b u)
              : Id tri.Config (pile_of (deg_apply 2 triangle_graph u))
                  (pile. (nat_add (u vertex_a) (u vertex_a))
                     (nat_add (u vertex_b) (u vertex_b)))) ∎

def lattice_class_residue (u v : Fin 2 → Nat)
  : Id tri.Z3 (class_residue (lattice 2 triangle_graph v u))
      (class_residue (lattice 2 triangle_graph u v))
  ≔ calc
  class_residue (lattice 2 triangle_graph v u)
  = tri.z3_add (class_residue (adj_apply 2 triangle_graph v))
      (class_residue (deg_apply 2 triangle_graph u))
      by class_residue_add (adj_apply 2 triangle_graph v)
           (deg_apply 2 triangle_graph u)
  = tri.z3_add (class_residue (deg_apply 2 triangle_graph v))
      (class_residue (adj_apply 2 triangle_graph u))
      by refl tri.z3_add (class_residue_adj_deg v)
           (inv tri.Z3 (class_residue (adj_apply 2 triangle_graph u))
              (class_residue (deg_apply 2 triangle_graph u))
              (class_residue_adj_deg u))
  = tri.z3_add (class_residue (adj_apply 2 triangle_graph u))
      (class_residue (deg_apply 2 triangle_graph v))
      by tri.z3_add_comm (class_residue (deg_apply 2 triangle_graph v))
           (class_residue (adj_apply 2 triangle_graph u))
  = class_residue (lattice 2 triangle_graph u v)
      by ← class_residue_add (adj_apply 2 triangle_graph u)
             (deg_apply 2 triangle_graph v) ∎

def residue_from_same_class (c d : tri.Config)
  (s : SameClass 2 triangle_graph (chips_of c) (chips_of d))
  : Id tri.Z3 (tri.residue c) (tri.residue d)
  ≔
  let u : Fin 2 → Nat ≔ s .fst in
  let v : Fin 2 → Nat ≔ s .snd .fst in
  let t : tri.Z3 ≔ class_residue (lattice 2 triangle_graph u v) in
  calc
    tri.residue c
    = class_residue (chips_of c)
        by ← ap tri.residue (pile_of_chips_of c)
    = class_residue (chips_of d)
        by tri.z3_cancel_right (class_residue (chips_of c))
             (class_residue (chips_of d)) t
             (calc
                tri.z3_add (class_residue (chips_of c)) t
                = class_residue
                    (vadd 2 (chips_of c) (lattice 2 triangle_graph u v))
                    by ← class_residue_add (chips_of c)
                           (lattice 2 triangle_graph u v)
                = class_residue
                    (vadd 2 (chips_of d) (lattice 2 triangle_graph v u))
                    by ap class_residue (s .snd .snd)
                = tri.z3_add (class_residue (chips_of d))
                    (class_residue (lattice 2 triangle_graph v u))
                    by class_residue_add (chips_of d)
                         (lattice 2 triangle_graph v u)
                = tri.z3_add (class_residue (chips_of d)) t
                    by ap (tri.z3_add (class_residue (chips_of d)))
                         (lattice_class_residue u v) ∎)
    = tri.residue d
        by ap tri.residue (pile_of_chips_of d) ∎

{` So on all of Config 2 the classes are exactly the fibres of the
residue, which takes every value in ℤ/3: as a setoid, the critical group
of the triangle is ℤ/3. `}
def class_residue_rep (t : tri.Z3) : Id tri.Z3 (class_residue (rep_of t)) t
  ≔ match t [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

def same_class_from_class_residue (x y : Config 2)
  (p : Id tri.Z3 (class_residue x) (class_residue y))
  : SameClass 2 triangle_graph x y
  ≔ same_class_trans 2 triangle_graph x (chips_of (pile_of x)) y
      (same_class_from_id 2 triangle_graph x (chips_of (pile_of x))
         (inv (Config 2) (chips_of (pile_of x)) x (chips_of_pile_of x)))
      (same_class_trans 2 triangle_graph (chips_of (pile_of x))
         (chips_of (pile_of y)) y
         (same_class_from_residue (pile_of x) (pile_of y) p)
         (same_class_from_id 2 triangle_graph (chips_of (pile_of y)) y
            (chips_of_pile_of y)))

def class_residue_from_same_class (x y : Config 2)
  (s : SameClass 2 triangle_graph x y)
  : Id tri.Z3 (class_residue x) (class_residue y)
  ≔ residue_from_same_class (pile_of x) (pile_of y)
      (same_class_trans 2 triangle_graph (chips_of (pile_of x)) x
         (chips_of (pile_of y))
         (same_class_from_id 2 triangle_graph (chips_of (pile_of x)) x
            (chips_of_pile_of x))
         (same_class_trans 2 triangle_graph x y (chips_of (pile_of y)) s
            (same_class_from_id 2 triangle_graph y (chips_of (pile_of y))
               (inv (Config 2) (chips_of (pile_of y)) y
                  (chips_of_pile_of y)))))

{` The triangle's quotient, constructed. The critical group is the
quotient of configurations by SameClass, which Narya cannot form as a
quotient type. For the triangle it can be built from the representatives
that the residue picks; critical_group.ny builds it from recurrent
configurations for every graph whose sink is global, and the two are
compared at the end of this file. class_residue is a surjection onto ℤ/3
whose fibres are exactly the classes, and ℤ/3 with class_residue has the
universal property of the quotient: every map that respects SameClass
factors through class_residue, the factor is unique, and it preserves
addition when the map does. Into a set, the type of factorisations is
contractible, which is the universal property in its homotopy-theoretic
form. This constructs one particular quotient; it does not provide
quotient types in general. `}
def Respects (X : Type) (f : Config 2 → X) : Type
  ≔ (x y : Config 2) → SameClass 2 triangle_graph x y → Id X (f x) (f y)

def quotient_lift (X : Type) (f : Config 2 → X) (t : tri.Z3) : X
  ≔ f (rep_of t)

def quotient_lift_factor (X : Type) (f : Config 2 → X) (h : Respects X f)
  (x : Config 2)
  : Id X (f x) (quotient_lift X f (class_residue x))
  ≔ h x (rep_of (class_residue x))
      (same_class_from_class_residue x (rep_of (class_residue x))
         (inv tri.Z3 (class_residue (rep_of (class_residue x)))
            (class_residue x) (class_residue_rep (class_residue x))))

def quotient_lift_unique (X : Type) (f : Config 2 → X) (g : tri.Z3 → X)
  (k : (x : Config 2) → Id X (f x) (g (class_residue x))) (t : tri.Z3)
  : Id X (g t) (quotient_lift X f t)
  ≔ cat X (g t) (g (class_residue (rep_of t))) (f (rep_of t))
      (ap g (inv tri.Z3 (class_residue (rep_of t)) t (class_residue_rep t)))
      (inv X (f (rep_of t)) (g (class_residue (rep_of t))) (k (rep_of t)))

def quotient_lift_add (X : Type) (add : X → X → X) (f : Config 2 → X)
  (h : Respects X f)
  (m : (x y : Config 2) → Id X (f (vadd 2 x y)) (add (f x) (f y)))
  (t u : tri.Z3)
  : Id X (quotient_lift X f (tri.z3_add t u))
      (add (quotient_lift X f t) (quotient_lift X f u))
  ≔
  let sum
    : Id tri.Z3 (class_residue (vadd 2 (rep_of t) (rep_of u)))
        (tri.z3_add t u)
    ≔ cat tri.Z3 (class_residue (vadd 2 (rep_of t) (rep_of u)))
        (tri.z3_add (class_residue (rep_of t)) (class_residue (rep_of u)))
        (tri.z3_add t u) (class_residue_add (rep_of t) (rep_of u))
        (refl tri.z3_add (class_residue_rep t) (class_residue_rep u)) in
  calc
    f (rep_of (tri.z3_add t u))
    = f (rep_of (class_residue (vadd 2 (rep_of t) (rep_of u))))
        by ← ap (z ↦ f (rep_of z)) sum
    = f (vadd 2 (rep_of t) (rep_of u))
        by ← quotient_lift_factor X f h (vadd 2 (rep_of t) (rep_of u))
    = add (f (rep_of t)) (f (rep_of u))
        by m (rep_of t) (rep_of u) ∎

def Factorisation (X : Type) (f : Config 2 → X) : Type
  ≔ Pair (tri.Z3 → X)
      (g ↦ (x : Config 2) → Id X (f x) (g (class_residue x)))

def quotient_universal (X : Type) (s : IsSet X) (f : Config 2 → X)
  (h : Respects X f)
  : Contr (Factorisation X f)
  ≔ (
  centre ≔ (quotient_lift X f, quotient_lift_factor X f h),
  contract ≔ v ↦
    let e : Id (tri.Z3 → X) (v .fst) (quotient_lift X f)
      ≔ funext tri.Z3 X (v .fst) (quotient_lift X f)
          (quotient_lift_unique X f (v .fst) (v .snd)) in
    (e,
     x ⤇
       is_set_square X s (f x.0) (f x.1) (v .fst (class_residue x.0))
         (quotient_lift X f (class_residue x.1)) (refl f x.2)
         (e (refl class_residue x.2)) (v .snd x.0)
         (quotient_lift_factor X f h x.1)))

{` For example, the residue read in the library's ℤ/3 respects the
classes, so it factors uniquely through the quotient, and the factor is
z3_fin. `}
def residue_fin_respects
  : Respects (Fin 3) (x ↦ tri.z3_fin (class_residue x))
  ≔ x y s ↦ ap tri.z3_fin (class_residue_from_same_class x y s)

def residue_fin_universal
  : Contr (Factorisation (Fin 3) (x ↦ tri.z3_fin (class_residue x)))
  ≔ quotient_universal (Fin 3) (fin_is_set 3)
      (x ↦ tri.z3_fin (class_residue x)) residue_fin_respects

def residue_fin_factor (t : tri.Z3)
  : Id (Fin 3) (residue_fin_universal .centre .fst t) (tri.z3_fin t)
  ≔ match t [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

{` Recurrence. The triangle's IsRecurrent of triangle_cokernel.ny is
Accessible of critical_group.ny on the triangle, under chips_of, both
ways; so it has maps both ways to the proposition Recurrent. `}
def chips_of_add (c d : tri.Config)
  : Id (Config 2) (chips_of (tri.pile_add c d))
      (vadd 2 (chips_of c) (chips_of d))
  ≔ match c, d [
| pile. a b, pile. x y ↦
    funext (Fin 2) Nat (chips_of (tri.pile_add (pile. a b) (pile. x y)))
      (vadd 2 (chips_of (pile. a b)) (chips_of (pile. x y)))
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])]

def accessible_from_tri_recurrent (c : tri.Config) (h : tri.IsRecurrent c)
  : Accessible 2 triangle_graph triangle_reachable (chips_of c)
  ≔ d ↦
  let x : tri.Config ≔ h (pile_of d) .fst in
  (chips_of x,
   calc
     stab 2 triangle_graph triangle_reachable (vadd 2 d (chips_of x))
     = stab 2 triangle_graph triangle_reachable
         (vadd 2 (chips_of (pile_of d)) (chips_of x))
         by ← ap
                (y ↦
                 stab 2 triangle_graph triangle_reachable
                   (vadd 2 y (chips_of x))) (chips_of_pile_of d)
     = stab 2 triangle_graph triangle_reachable
         (chips_of (tri.pile_add (pile_of d) x))
         by ← ap (stab 2 triangle_graph triangle_reachable)
                (chips_of_add (pile_of d) x)
     = chips_of (tri.stab (tri.pile_add (pile_of d) x))
         by stab_triangle (tri.pile_add (pile_of d) x)
     = chips_of c
         by ap chips_of (h (pile_of d) .snd) ∎)

def tri_recurrent_from_accessible (c : tri.Config)
  (a : Accessible 2 triangle_graph triangle_reachable (chips_of c))
  : tri.IsRecurrent c
  ≔ d ↦
  let x : Config 2 ≔ a (chips_of d) .fst in
  (pile_of x,
   calc
     tri.stab (tri.pile_add d (pile_of x))
     = pile_of (chips_of (tri.stab (tri.pile_add d (pile_of x))))
         by ← pile_of_chips_of (tri.stab (tri.pile_add d (pile_of x)))
     = pile_of
         (stab 2 triangle_graph triangle_reachable
            (chips_of (tri.pile_add d (pile_of x))))
         by ← ap pile_of (stab_triangle (tri.pile_add d (pile_of x)))
     = pile_of
         (stab 2 triangle_graph triangle_reachable
            (vadd 2 (chips_of d) (chips_of (pile_of x))))
         by ap (y ↦ pile_of (stab 2 triangle_graph triangle_reachable y))
              (chips_of_add d (pile_of x))
     = pile_of
         (stab 2 triangle_graph triangle_reachable (vadd 2 (chips_of d) x))
         by ap
              (y ↦
               pile_of
                 (stab 2 triangle_graph triangle_reachable
                    (vadd 2 (chips_of d) y))) (chips_of_pile_of x)
     = pile_of (chips_of c)
         by ap pile_of (a (chips_of d) .snd)
     = c
         by pile_of_chips_of c ∎)

def recurrent_from_tri_recurrent (c : tri.Config) (h : tri.IsRecurrent c)
  : Recurrent 2 triangle_graph triangle_reachable (chips_of c)
  ≔ recurrent_from_accessible 2 triangle_graph triangle_reachable
      (chips_of c) (accessible_from_tri_recurrent c h)

def tri_recurrent_from_recurrent (c : tri.Config)
  (h : Recurrent 2 triangle_graph triangle_reachable (chips_of c))
  : tri.IsRecurrent c
  ≔ tri_recurrent_from_accessible c
      (accessible_from_recurrent 2 triangle_graph triangle_reachable
         (chips_of c) h)

{` The recurrent group of the triangle is ℤ/3. The recurrent
configurations with recurrent_of, and ℤ/3 with class_residue, are both
quotients of the configurations by SameClass (recurrent_universal in
critical_group.ny, quotient_universal above). The residue factors
through recurrent_of, as a homomorphism to the library's ℤ/3 since the
residue is additive (triangle_recurrent_hom); recurrent_of factors
through class_residue (triangle_recurrent_of); and the two factors are
inverse to each other, so the homomorphism has contractible fibres: it
is an isomorphism (triangle_recurrent_equiv). `}
def triangle_residue_add (x y : Config 2)
  : Id (Fin 3) (tri.z3_fin (class_residue (vadd 2 x y)))
      (zmod_add 2 (tri.z3_fin (class_residue x))
         (tri.z3_fin (class_residue y)))
  ≔ cat (Fin 3) (tri.z3_fin (class_residue (vadd 2 x y)))
      (tri.z3_fin (tri.z3_add (class_residue x) (class_residue y)))
      (zmod_add 2 (tri.z3_fin (class_residue x))
         (tri.z3_fin (class_residue y)))
      (ap tri.z3_fin (class_residue_add x y))
      (tri.z3_fin_add (class_residue x) (class_residue y))

def triangle_recurrent_hom
  : GroupHom (RecurrentConfig 2 triangle_graph triangle_reachable) (Fin 3)
      (recurrent_group 2 triangle_graph triangle_reachable) (zmod_group 2)
  ≔ recurrent_lift_hom 2 triangle_graph triangle_reachable (Fin 3)
      (zmod_group 2) (x ↦ tri.z3_fin (class_residue x))
      residue_fin_respects triangle_residue_add

def triangle_recurrent_of (t : Fin 3)
  : RecurrentConfig 2 triangle_graph triangle_reachable
  ≔ quotient_lift (RecurrentConfig 2 triangle_graph triangle_reachable)
      (recurrent_of 2 triangle_graph triangle_reachable) (tri.fin_z3 t)

def triangle_hom_of (t : Fin 3)
  : Id (Fin 3) (triangle_recurrent_hom .map (triangle_recurrent_of t)) t
  ≔
  let c : Config 2 ≔ rep_of (tri.fin_z3 t) in
  calc
    tri.z3_fin
      (class_residue
         (recurrent_of 2 triangle_graph triangle_reachable c .fst))
    = tri.z3_fin (class_residue c)
        by ← ap tri.z3_fin
               (class_residue_from_same_class c
                  (recurrent_of 2 triangle_graph triangle_reachable c .fst)
                  (same_class_recurrent_of 2 triangle_graph
                     triangle_reachable c))
    = tri.z3_fin (tri.fin_z3 t)
        by ap tri.z3_fin (class_residue_rep (tri.fin_z3 t))
    = t
        by tri.z3_fin_z3 t ∎

def triangle_of_hom
  (x : RecurrentConfig 2 triangle_graph triangle_reachable)
  : Id (RecurrentConfig 2 triangle_graph triangle_reachable)
      (triangle_recurrent_of (triangle_recurrent_hom .map x)) x
  ≔
  let t : tri.Z3 ≔ class_residue (x .fst) in
  calc
    recurrent_of 2 triangle_graph triangle_reachable
      (rep_of (tri.fin_z3 (tri.z3_fin t)))
    = recurrent_of 2 triangle_graph triangle_reachable (rep_of t)
        by ap
             (z ↦
              recurrent_of 2 triangle_graph triangle_reachable (rep_of z))
             (tri.fin_z3_fin t)
    = recurrent_of 2 triangle_graph triangle_reachable (x .fst)
        by recurrent_of_from_same_class 2 triangle_graph triangle_reachable
             (rep_of t) (x .fst)
             (same_class_from_class_residue (rep_of t) (x .fst)
                (class_residue_rep t))
    = x
        by recurrent_of_recurrent 2 triangle_graph triangle_reachable x ∎

def triangle_recurrent_equiv (t : Fin 3)
  : Contr
      (Fibre (RecurrentConfig 2 triangle_graph triangle_reachable) (Fin 3)
         (triangle_recurrent_hom .map) t)
  ≔ contr_fibre_from_inverse
      (RecurrentConfig 2 triangle_graph triangle_reachable) (Fin 3)
      (fin_is_set 3) (triangle_recurrent_hom .map) triangle_recurrent_of
      triangle_of_hom triangle_hom_of t
