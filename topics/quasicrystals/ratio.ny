{` The ratio of long to short tiles tends to φ.

The geometric length of a word, with long tiles of length φ and short
ones of length 1, is a number a + b φ. Substitution multiplies it by φ
(length_after_inflate): (φ, 1) is an eigenvector of the substitution
matrix, for the eigenvalue φ.

A point (l, s) of the strip satisfies s φ < l + 1 and l < (s + 1) φ, so
l − s φ lies between −1 and φ. Hence l / s is within φ / s of φ: for
every M ≥ 1, once s ≥ 2 M, both M l < M s φ + s and M s φ < M l + s,
that is |l / s − φ| < 1 / M (ratio_close). Every point of the walk lies
in the strip, and so does (fib (n + 1), fib n) (fib_strip), the counts
of generation n; so the ratio fib (n + 1) / fib n tends to φ
(fib_ratio). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/list"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"

{` The geometric length (number of short tiles) + (number of long tiles) φ. `}
def geo_length (w : Word) : NPhi ≔ (short_count w, long_count w)

def length_after_inflate (w : Word)
  : Id NPhi (geo_length (inflate w)) (np_phi (geo_length w))
  ≔ (
  shorts_after_inflate w,
  cat Nat (long_count (inflate w)) (nat_add (long_count w) (short_count w))
    (nat_add (short_count w) (long_count w)) (matrix_law w .fst)
    (nat_add_comm (long_count w) (short_count w)))

{` The image of a point of the strip under (l, s) ↦ (s + l, l) lies in the
strip. `}
def strip_image (l s : Nat) (h : Strip l s) : Strip (nat_add s l) l ≔ (
  above_phi_from_le (nat_add s l) l (strip_window l s h .fst),
  phi_le_lt_trans (nat_add s l, zero.) (suc. (nat_add s l), zero.)
    (zero., suc. l)
    (phi_le_of_cle (nat_add s l, zero.) (suc. (nat_add s l), zero.)
       (le_suc (nat_add s l), ())) (below_at_image l s (h .fst)))

{` Consecutive Fibonacci numbers lie in the strip. `}
def fib_strip (n : Nat) : Strip (fib (suc. n)) (fib n) ≔ match n [
| zero. ↦ (above_phi_zero 1, one_lt_phi)
| suc. n ↦
    tr Nat (x ↦ Strip x (fib (suc. n))) (nat_add (fib n) (fib (suc. n)))
      (nat_add (fib (suc. n)) (fib n))
      (nat_add_comm (fib n) (fib (suc. n)))
      (strip_image (fib (suc. n)) (fib n) (fib_strip n))]

{` The ratio. With M = m + 1: if s ≥ 2 M then M l < s + M s φ and
M s φ < M l + s. `}
def ratio_close (m l s : Nat) (h : Strip l s)
  (big : Le (nat_add (suc. m) (suc. m)) s)
  : Prod (PhiLt (nat_mul l (suc. m), zero.) (s, nat_mul s (suc. m)))
      (PhiLt (zero., nat_mul s (suc. m))
         (nat_add (nat_mul l (suc. m)) s, zero.))
  ≔
  let M : Nat ≔ suc. m in
  let lM ≔ nat_mul l M in
  let sM ≔ nat_mul s M in
  let le_M_s : Le M s ≔ le_trans M (nat_add M M) s (le_add_left M M) big in
  let upper : PhiLt (lM, zero.) (zero., nat_add sM M)
    ≔ phi_lt_rw (lM, nat_mul zero. M) (lM, zero.)
        (nat_mul zero. M, nat_mul (suc. s) M) (zero., nat_add sM M)
        (refl lM, nat_mul_zero_left M)
        (nat_mul_zero_left M, mul_suc_left s M)
        (phi_lt_scale m (l, zero.) (zero., suc. s) (h .snd)) in
  let phi_M_le_s : PhiLe (zero., M) (s, zero.)
    ≔ phi_lt_weaken (zero., M) (s, zero.)
        (phi_lt_le_trans (zero., M) (nat_add M M, zero.) (s, zero.)
           (phi_mul_lt_double m)
           (phi_le_of_cle (nat_add M M, zero.) (s, zero.) (big, ()))) in
  let lower : PhiLt (zero., sM) (nat_add lM M, zero.)
    ≔ phi_lt_rw (nat_mul zero. M, sM) (zero., sM)
        (nat_mul (suc. l) M, nat_mul zero. M) (nat_add lM M, zero.)
        (nat_mul_zero_left M, refl sM)
        (mul_suc_left l M, nat_mul_zero_left M)
        (phi_lt_scale m (zero., s) (suc. l, zero.) (h .fst)) in
  (phi_lt_le_trans (lM, zero.) (zero., nat_add sM M) (s, sM) upper
     (phi_le_rw (zero., nat_add sM M) (zero., nat_add sM M)
        (nat_add zero. s, sM) (s, sM) (refl (zero., nat_add sM M))
        (nat_add_zero_left s, refl sM)
        (phi_le_add (zero., sM) (zero., sM) (zero., M) (s, zero.)
           (phi_le_refl (zero., sM)) phi_M_le_s)),
   phi_lt_le_trans (zero., sM) (nat_add lM M, zero.) (nat_add lM s, zero.)
     lower
     (phi_le_of_cle (nat_add lM M, zero.) (nat_add lM s, zero.)
        (add_le_add_left M s lM le_M_s, ())))

{` For every point of the walk, and for consecutive Fibonacci numbers:
fib (j + 3) / fib (j + 2) is within 1 / M of φ once j + 1 ≥ 2 M. `}
def walk_ratio (m k : Nat)
  (big : Le (nat_add (suc. m) (suc. m)) (walk_point k .snd))
  : Prod
      (PhiLt (nat_mul (walk_point k .fst) (suc. m), zero.)
         (walk_point k .snd, nat_mul (walk_point k .snd) (suc. m)))
      (PhiLt (zero., nat_mul (walk_point k .snd) (suc. m))
         (nat_add (nat_mul (walk_point k .fst) (suc. m))
            (walk_point k .snd),
          zero.))
  ≔ ratio_close m (walk_point k .fst) (walk_point k .snd)
      (walk_point_strip k) big

def fib_ratio (m j : Nat) (big : Le (nat_add (suc. m) (suc. m)) (suc. j))
  : Prod
      (PhiLt (nat_mul (fib (suc. (suc. (suc. j)))) (suc. m), zero.)
         (fib (suc. (suc. j)), nat_mul (fib (suc. (suc. j))) (suc. m)))
      (PhiLt (zero., nat_mul (fib (suc. (suc. j))) (suc. m))
         (nat_add (nat_mul (fib (suc. (suc. (suc. j)))) (suc. m))
            (fib (suc. (suc. j))),
          zero.))
  ≔ ratio_close m (fib (suc. (suc. (suc. j)))) (fib (suc. (suc. j)))
      (fib_strip (suc. (suc. j)))
      (le_trans (nat_add (suc. m) (suc. m)) (suc. j) (fib (suc. (suc. j)))
         big (fib_gt j))
