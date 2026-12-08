{` Uniform recurrence: every factor of the infinite Fibonacci word occurs
again and again, with gaps bounded in terms of the factor.

The map ψ (l, s) = (s + l, l) sends points of the strip to points of
the strip and, by inflate_legal, the word read from a point to its
substitute, read from the image. Take a factor u, with an occurrence
at position p, and let n = |u| + p, so that generation n contains u at
position p. For every walk point P_k, the walk from Q_k = ψⁿ⁺¹ (P_k)
reads σⁿ⁺¹ of the letter at P_k, which is generation n + 1 or
generation n, and so begins with generation n (legal_block). Q_k lies
on the walk at position N_k, the sum of its coordinates. Since the walk
from the origin reads generation n too, the walks from both points read
the same letters (same_reading), so u occurs at N_k + p.

The sum of the coordinates of ψʲ (l, s) is fib (j + 2) l + fib (j + 1) s
(psum_psi_pow), so N_{k + 1} − N_k is fib (n + 3) or fib (n + 2), at
least 1 and at most fib (n + 3) (block_step). Every position k₀ is
therefore followed by some N_k within fib (n + 3) (reach), so an
occurrence of u begins within fib (n + 3) + p after every position
(uniform_recurrence). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"
import "ratio"
import "complexity"

{` The inflation of points, and its iterates. `}
def psi (p : Prod Nat Nat) : Prod Nat Nat ≔ (
  nat_add (p .snd) (p .fst),
  p .fst)

def psi_pow (j : Nat) (p : Prod Nat Nat) : Prod Nat Nat ≔ match j [
| zero. ↦ p
| suc. j ↦ psi (psi_pow j p)]

def psi_pow_suc (j : Nat) (p : Prod Nat Nat)
  : Id (Prod Nat Nat) (psi_pow (suc. j) p) (psi_pow j (psi p))
  ≔ match j [ zero. ↦ refl (psi p) | suc. j ↦ ap psi (psi_pow_suc j p) ]

def psi_pow_strip (j : Nat) (p : Prod Nat Nat)
  (h : Strip (p .fst) (p .snd))
  : Strip (psi_pow j p .fst) (psi_pow j p .snd)
  ≔ match j [
| zero. ↦ h
| suc. j ↦
    strip_image (psi_pow j p .fst) (psi_pow j p .snd) (psi_pow_strip j p h)]

def legal_iterate (j : Nat) (p : Prod Nat Nat)
  (h : Strip (p .fst) (p .snd)) (v : Word) (g : Legal (p .fst) (p .snd) v)
  : Legal (psi_pow j p .fst) (psi_pow j p .snd) (iterate j v)
  ≔ match j [
| zero. ↦ g
| suc. j ↦
    inflate_legal (iterate j v) (psi_pow j p .fst) (psi_pow j p .snd)
      (psi_pow_strip j p h) (legal_iterate j p h v g)]

{` The origin is fixed. `}
def psi_pow_origin (j : Nat)
  : Id (Prod Nat Nat) (psi_pow j (zero., zero.)) (zero., zero.)
  ≔ match j [ zero. ↦ (zero., zero.) | suc. j ↦ ap psi (psi_pow_origin j) ]

{` Positions: the sum of the coordinates of ψʲ (l, s). `}
def psum (p : Prod Nat Nat) : Nat ≔ nat_add (p .fst) (p .snd)

def Nf (j : Nat) (p : Prod Nat Nat) : Nat
  ≔ nat_add (nat_mul (p .fst) (fib (suc. (suc. j))))
      (nat_mul (p .snd) (fib (suc. j)))

def nf_psi (j : Nat) (p : Prod Nat Nat)
  : Id Nat (Nf j (psi p)) (Nf (suc. j) p)
  ≔
  let l ≔ p .fst in
  let s ≔ p .snd in
  let F2 ≔ fib (suc. (suc. j)) in
  let F1 ≔ fib (suc. j) in
  calc
    nat_add (nat_mul (nat_add s l) F2) (nat_mul l F1)
    = nat_add (nat_add (nat_mul s F2) (nat_mul l F2)) (nat_mul l F1)
        by ap (x ↦ nat_add x (nat_mul l F1)) (nat_mul_add_right s l F2)
    = nat_add (nat_mul s F2) (nat_add (nat_mul l F2) (nat_mul l F1))
        by nat_add_assoc (nat_mul s F2) (nat_mul l F2) (nat_mul l F1)
    = nat_add (nat_mul s F2) (nat_mul l (nat_add F2 F1))
        by ← ap (nat_add (nat_mul s F2)) (nat_mul_add_left l F2 F1)
    = nat_add (nat_mul l (nat_add F2 F1)) (nat_mul s F2)
        by nat_add_comm (nat_mul s F2) (nat_mul l (nat_add F2 F1)) ∎

def psum_psi_pow (j : Nat) (p : Prod Nat Nat)
  : Id Nat (psum (psi_pow j p)) (Nf j p)
  ≔ match j [
| zero. ↦
    refl nat_add
      (inv Nat (nat_add zero. (p .fst)) (p .fst)
         (nat_add_zero_left (p .fst)))
      (inv Nat (nat_add zero. (p .snd)) (p .snd)
         (nat_add_zero_left (p .snd)))
| suc. j ↦
    cat Nat (psum (psi_pow (suc. j) p)) (psum (psi_pow j (psi p)))
      (Nf (suc. j) p) (ap psum (psi_pow_suc j p))
      (cat Nat (psum (psi_pow j (psi p))) (Nf j (psi p)) (Nf (suc. j) p)
         (psum_psi_pow j (psi p)) (nf_psi j p))]

{` One step of the walk moves Nf by fib (j + 2) or fib (j + 1). `}
def weight (j : Nat) (t : Tile) : Nat ≔ match t [
| long. ↦ fib (suc. (suc. j))
| short. ↦ fib (suc. j)]

def fib_mono (j : Nat) : Le (fib (suc. j)) (fib (suc. (suc. j)))
  ≔ le_add_right (fib (suc. j)) (fib (suc. j)) (fib j)
      (le_refl (fib (suc. j)))

def weight_pos (j : Nat) (t : Tile) : Le 1 (weight j t) ≔ match t [
| long. ↦ fib_pos (suc. j)
| short. ↦ fib_pos j]

def weight_le (j : Nat) (t : Tile) : Le (weight j t) (fib (suc. (suc. j)))
  ≔ match t [ long. ↦ le_refl (fib (suc. (suc. j))) | short. ↦ fib_mono j ]

def nf_move (j l s : Nat) (t : Tile)
  : Id Nat (Nf j (move l s t)) (nat_add (Nf j (l, s)) (weight j t))
  ≔
  let F2 ≔ fib (suc. (suc. j)) in
  let F1 ≔ fib (suc. j) in
  match t [
  | long. ↦
      cat Nat (nat_add (nat_mul (suc. l) F2) (nat_mul s F1))
        (nat_add (nat_add (nat_mul l F2) F2) (nat_mul s F1))
        (nat_add (nat_add (nat_mul l F2) (nat_mul s F1)) F2)
        (ap (x ↦ nat_add x (nat_mul s F1)) (nat_mul_suc_left l F2))
        (nat_add_right_comm (nat_mul l F2) F2 (nat_mul s F1))
  | short. ↦
      cat Nat (nat_add (nat_mul l F2) (nat_mul (suc. s) F1))
        (nat_add (nat_mul l F2) (nat_add (nat_mul s F1) F1))
        (nat_add (nat_add (nat_mul l F2) (nat_mul s F1)) F1)
        (ap (nat_add (nat_mul l F2)) (nat_mul_suc_left s F1))
        (inv Nat (nat_add (nat_add (nat_mul l F2) (nat_mul s F1)) F1)
           (nat_add (nat_mul l F2) (nat_add (nat_mul s F1) F1))
           (nat_add_assoc (nat_mul l F2) (nat_mul s F1) F1))]

{` The positions N_k of the points ψⁿ⁺¹ (P_k) on the walk. `}
def block_pos (n k : Nat) : Nat ≔ psum (psi_pow (suc. n) (walk_point k))

def block_step (n k : Nat)
  : Pair Nat
      (w ↦
       Prod (Id Nat (block_pos n (suc. k)) (nat_add (block_pos n k) w))
         (Prod (Le 1 w) (Le w (fib (suc. (suc. (suc. n)))))))
  ≔
  let j : Nat ≔ suc. n in
  let P ≔ walk_point k in
  let t ≔ fib_word k in
  (weight j t,
   (cat Nat (block_pos n (suc. k)) (Nf j (move (P .fst) (P .snd) t))
      (nat_add (block_pos n k) (weight j t))
      (psum_psi_pow j (walk_point (suc. k)))
      (cat Nat (Nf j (move (P .fst) (P .snd) t))
         (nat_add (Nf j (P .fst, P .snd)) (weight j t))
         (nat_add (block_pos n k) (weight j t))
         (nf_move j (P .fst) (P .snd) t)
         (ap (x ↦ nat_add x (weight j t))
            (inv Nat (block_pos n k) (Nf j P) (psum_psi_pow j P)))),
    (weight_pos j t, weight_le j t)))

{` Bounded gaps: a sequence starting at 0 that rises by at least 1 and
at most G at each step comes within G after every position. `}
def reach (G : Nat) (N : Nat → Nat) (z : Id Nat (N zero.) zero.)
  (up : (k : Nat) → Le (suc. (N k)) (N (suc. k)))
  (gap : (k : Nat) → Le (N (suc. k)) (nat_add (N k) G)) (k0 : Nat)
  : Pair Nat (k ↦ Prod (Le k0 (N k)) (Le (N k) (nat_add k0 G)))
  ≔ match k0 [
| zero. ↦ (
    zero.,
    ((),
     le_from_id zero. (N zero.) (nat_add zero. G)
       (inv Nat (N zero.) zero. z) ()))
| suc. k0 ↦
    let r ≔ reach G N z up gap k0 in
    let k ≔ r .fst in
    let next : Le (nat_add k0 G) (nat_add (suc. k0) G)
      ≔ add_le_add_right k0 (suc. k0) G (le_suc k0) in
    match le_dec (suc. k0) (N k) [
    | inl. lo ↦ (
        k,
        (lo,
         le_trans (N k) (nat_add k0 G) (nat_add (suc. k0) G) (r .snd .snd)
           next))
    | inr. no ↦
        let e : Id Nat (N k) k0
          ≔ le_antisym (N k) k0 (lt_from_not_le (suc. k0) (N k) no)
              (r .snd .fst) in
        (suc. k,
         (le_from_id (suc. (N k)) (suc. k0) (N (suc. k)) (suc. e) (up k),
          le_trans (N (suc. k)) (nat_add k0 G) (nat_add (suc. k0) G)
            (le_from_id_upper (N (suc. k)) (nat_add (N k) G) (nat_add k0 G)
               (ap (x ↦ nat_add x G) e) (gap k)) next))]]

{` The walk from ψⁿ⁺¹ (P_k) begins with generation n. `}
def tile_cases (t : Tile) : Sum (Id Tile t long.) (Id Tile t short.)
  ≔ match t [ long. ↦ inl. long. | short. ↦ inr. short. ]

def gen_prefix_of_letter (n : Nat) (x : Tile)
  : IsPrefix Tile (generation n) (iterate (suc. n) (cons. x nil.))
  ≔ match x [
| long. ↦ generation_prefix n
| short. ↦ (
    nil.,
    cat Word (append Tile (generation n) nil.) (generation n)
      (iterate (suc. n) (cons. short. nil.))
      (append_nil_right Tile (generation n))
      (inv Word (iterate (suc. n) (cons. short. nil.)) (generation n)
         (iterate_suc n (cons. short. nil.))))]

def legal_of_prefix (u v : Word) (l s : Nat) (pr : IsPrefix Tile u v)
  (g : Legal l s v)
  : Legal l s u
  ≔ legal_prefix u (pr .fst) l s
      (tr Word (Legal l s) v (append Tile u (pr .fst))
         (inv Word (append Tile u (pr .fst)) v (pr .snd)) g)

def legal_block (n k : Nat)
  : Legal (walk_point (block_pos n k) .fst)
      (walk_point (block_pos n k) .snd) (generation n)
  ≔
  let P ≔ walk_point k in
  let hP ≔ walk_point_strip k in
  let Q ≔ psi_pow (suc. n) P in
  let hQ ≔ psi_pow_strip (suc. n) P hP in
  let gQ : Legal (Q .fst) (Q .snd) (generation n)
    ≔ match tile_cases (fib_word k) [
  | inl. e ↦
      legal_of_prefix (generation n) (iterate (suc. n) (cons. long. nil.))
        (Q .fst) (Q .snd) (gen_prefix_of_letter n long.)
        (legal_iterate (suc. n) P hP (cons. long. nil.) (e, ()))
  | inr. e ↦
      legal_of_prefix (generation n) (iterate (suc. n) (cons. short. nil.))
        (Q .fst) (Q .snd) (gen_prefix_of_letter n short.)
        (legal_iterate (suc. n) P hP (cons. short. nil.) (e, ()))] in
  tr (Prod Nat Nat) (R ↦ Legal (R .fst) (R .snd) (generation n)) Q
    (walk_point (psum Q)) (strip_on_walk (Q .fst) (Q .snd) hQ) gQ

{` Two walk points that read the same word W read the same letters
inside it. `}
def wread (r x : Nat) : Word
  ≔ walk_word r (walk_point x .fst) (walk_point x .snd)

def walk_tile_cons (r l s : Nat) (t : Tile)
  : Id Word (walk_tile r l s t)
      (cons. t (walk_word r (move l s t .fst) (move l s t .snd)))
  ≔ match t [
| long. ↦ refl (walk_tile r l s long.)
| short. ↦ refl (walk_tile r l s short.)]

def legal_next (a : Nat) (x : Tile) (W : Word)
  (g : Legal (walk_point a .fst) (walk_point a .snd) (cons. x W))
  : Prod (Id Tile (fib_word a) x)
      (Legal (walk_point (suc. a) .fst) (walk_point (suc. a) .snd) W)
  ≔
  let P ≔ walk_point a in
  match x [
  | long. ↦ (
      g .fst,
      tr Tile
        (t ↦
         Legal (move (P .fst) (P .snd) t .fst)
           (move (P .fst) (P .snd) t .snd) W) long. (fib_word a)
        (inv Tile (fib_word a) long. (g .fst)) (g .snd))
  | short. ↦ (
      g .fst,
      tr Tile
        (t ↦
         Legal (move (P .fst) (P .snd) t .fst)
           (move (P .fst) (P .snd) t .snd) W) short. (fib_word a)
        (inv Tile (fib_word a) short. (g .fst)) (g .snd))]

def same_prefix (r a b : Nat) (W : Word)
  (g : Legal (walk_point a .fst) (walk_point a .snd) W)
  (g' : Legal (walk_point b .fst) (walk_point b .snd) W)
  (bound : Le r (length Tile W))
  : Id Word (wread r a) (wread r b)
  ≔ match r [
| zero. ↦ nil.
| suc. r ↦ match W [
  | nil. ↦ match bound [ ]
  | cons. x W ↦
      let la ≔ legal_next a x W g in
      let lb ≔ legal_next b x W g' in
      cat Word (wread (suc. r) a) (cons. (fib_word a) (wread r (suc. a)))
        (wread (suc. r) b)
        (walk_tile_cons r (walk_point a .fst) (walk_point a .snd)
           (fib_word a))
        (cat Word (cons. (fib_word a) (wread r (suc. a)))
           (cons. (fib_word b) (wread r (suc. b))) (wread (suc. r) b)
           (cons.
              (cat Tile (fib_word a) x (fib_word b) (la .fst)
                 (inv Tile (fib_word b) x (lb .fst)))
              (same_prefix r (suc. a) (suc. b) W (la .snd) (lb .snd) bound))
           (inv Word (wread (suc. r) b)
              (cons. (fib_word b) (wread r (suc. b)))
              (walk_tile_cons r (walk_point b .fst) (walk_point b .snd)
                 (fib_word b))))]]

def same_reading (i r a b : Nat) (W : Word)
  (g : Legal (walk_point a .fst) (walk_point a .snd) W)
  (g' : Legal (walk_point b .fst) (walk_point b .snd) W)
  (bound : Le (nat_add r i) (length Tile W))
  : Id Word (wread r (nat_add a i)) (wread r (nat_add b i))
  ≔ match i [
| zero. ↦ same_prefix r a b W g g' bound
| suc. i ↦ match W [
  | nil. ↦ match bound [ ]
  | cons. x W ↦
      let la ≔ legal_next a x W g in
      let lb ≔ legal_next b x W g' in
      cat Word (wread r (suc. (nat_add a i)))
        (wread r (nat_add (suc. a) i)) (wread r (suc. (nat_add b i)))
        (ap (wread r)
           (inv Nat (nat_add (suc. a) i) (suc. (nat_add a i))
              (nat_add_suc_left a i)))
        (cat Word (wread r (nat_add (suc. a) i))
           (wread r (nat_add (suc. b) i)) (wread r (suc. (nat_add b i)))
           (same_reading i r (suc. a) (suc. b) W (la .snd) (lb .snd) bound)
           (ap (wread r) (nat_add_suc_left b i)))]]

{` After every position k₀, an occurrence of u begins within
fib (n + 3) + p, where p is the position of an occurrence of u and
n = |u| + p. `}
def uniform_recurrence (u : Word) (h : IsFactor u)
  : Pair Nat
      (G ↦
       (k0 : Nat)
       → Pair Nat
           (m ↦
            Prod (Le k0 m)
              (Prod (Le m (nat_add k0 G))
                 (Id Word (wread (length Tile u) m) u))))
  ≔
  let pos ≔ factor_position u h in
  let p ≔ pos .fst in
  let r ≔ length Tile u in
  let n ≔ nat_add r p in
  let F ≔ fib (suc. (suc. (suc. n))) in
  let bound : Le (nat_add r p) (length Tile (generation n))
    ≔ le_from_id_upper n (fib (suc. (suc. n))) (length Tile (generation n))
        (inv Nat (length Tile (generation n)) (fib (suc. (suc. n)))
           (generation_length n))
        (le_trans n (suc. n) (fib (suc. (suc. n))) (le_suc n) (fib_gt n))
    in
  (nat_add F p,
   k0 ↦
     let found
       ≔ reach F (block_pos n) (ap psum (psi_pow_origin (suc. n)))
           (k ↦
            le_from_id_upper (suc. (block_pos n k))
              (nat_add (block_pos n k) (block_step n k .fst))
              (block_pos n (suc. k))
              (inv Nat (block_pos n (suc. k))
                 (nat_add (block_pos n k) (block_step n k .fst))
                 (block_step n k .snd .fst))
              (add_le_add_left 1 (block_step n k .fst) (block_pos n k)
                 (block_step n k .snd .snd .fst)))
           (k ↦
            le_from_id (nat_add (block_pos n k) (block_step n k .fst))
              (block_pos n (suc. k)) (nat_add (block_pos n k) F)
              (inv Nat (block_pos n (suc. k))
                 (nat_add (block_pos n k) (block_step n k .fst))
                 (block_step n k .snd .fst))
              (add_le_add_left (block_step n k .fst) F (block_pos n k)
                 (block_step n k .snd .snd .snd))) k0 in
     let k ≔ found .fst in
     let N ≔ block_pos n k in
     (nat_add N p,
      (le_trans k0 N (nat_add N p) (found .snd .fst)
         (le_add_right N N p (le_refl N)),
       (le_from_id_upper (nat_add N p) (nat_add (nat_add k0 F) p)
          (nat_add k0 (nat_add F p)) (nat_add_assoc k0 F p)
          (add_le_add_right N (nat_add k0 F) p (found .snd .snd)),
        cat Word (wread r (nat_add N p)) (wread r (nat_add zero. p)) u
          (inv Word (wread r (nat_add zero. p)) (wread r (nat_add N p))
             (same_reading p r zero. N (generation n) (generation_legal n)
                (legal_block n k) bound))
          (cat Word (wread r (nat_add zero. p)) (wread r p) u
             (ap (wread r) (nat_add_zero_left p)) (pos .snd))))))
