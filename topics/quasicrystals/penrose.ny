{` Penrose rhombs: the algebra behind the golden ratio in two dimensions.

The thick and thin Penrose rhombs have unit edges. With the edges along
powers of ζ = e^{2πi/5}, the thick rhomb is spanned by 1 and ζ, with
angle 2π/5, and the thin one by 1 and ζ², with angle 4π/5, whose area is
that of the angle π/5. Their areas are the imaginary parts of ζ and ζ²,
(ζ − ζ⁴) / 2i and (ζ² − ζ³) / 2i. In Z[ζ] (from crystallographic.ny) the
element g = −(ζ² + ζ³) satisfies g² = g + 1 (golden_square), and
ζ − ζ⁴ = g (ζ² − ζ³) (area_ratio). Under ζ ↦ e^{2πi/5}, g is
2 cos(π/5) = φ, so the areas are in the golden ratio. The trace of the
rotation by 2π/5, ζ + ζ⁴ = g − 1 (trace_golden), is a root of
t² + t − 1 (trace_root), the polynomial of no_integer_root in
lib/int.ny. The
embedding into the complex numbers is not formalised: the statements
here are identities in Z[ζ].

Under the standard inflation of the rhomb tiling, a thick rhomb becomes
two thick and one thin, and a thin rhomb one of each (exactly so for the
half rhombs, the Robinson triangles), so the counts
(thick, thin) change by the matrix [[2, 1], [1, 1]] (penrose_matrix).
This is the square of the Fibonacci substitution matrix: the step is
the Fibonacci step taken twice (penrose_step). From one thick rhomb the
counts are consecutive Fibonacci numbers fib (2k + 1) and fib (2k)
(penrose_counts_fib), so the ratio of thick to thin rhombs tends to φ
(penrose_ratio, from fib_ratio in ratio.ny). The total area, n + t φ in
units of the thin rhomb, is multiplied by φ² under inflation
(area_after_inflation): (φ, 1) is an eigenvector for the dominant
eigenvalue φ², which is a root of λ² − 3 λ + 1 (phi_squared_root).

The tilings themselves, their matching rules, which force
aperiodicity, and de Bruijn's projection from five dimensions are not
formalised. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/golden"
import "../../lib/int"
import "ratio"
import "crystallographic"

{` Counts of thick and thin rhombs. `}
def fib_step (p : Prod Nat Nat) : Prod Nat Nat ≔ (
  nat_add (p .fst) (p .snd),
  p .fst)

def penrose_step (p : Prod Nat Nat) : Prod Nat Nat ≔ fib_step (fib_step p)

def penrose_matrix (t n : Nat)
  : Id (Prod Nat Nat) (penrose_step (t, n))
      (nat_add (nat_add t t) n, nat_add t n)
  ≔ (nat_add_right_comm t n t, refl (nat_add t n))

def penrose_counts (k : Nat) : Prod Nat Nat ≔ match k [
| zero. ↦ (1, 0)
| suc. k ↦ penrose_step (penrose_counts k)]

def penrose_counts_fib (k : Nat)
  : Id (Prod Nat Nat) (penrose_counts k)
      (fib (suc. (double k)), fib (double k))
  ≔ match k [
| zero. ↦ (suc. zero., zero.)
| suc. k ↦ ap penrose_step (penrose_counts_fib k)]

def times_suc (m x : Nat) : Nat ≔ nat_mul x (suc. m)

{` The ratio of thick to thin rhombs tends to φ: after k + 1 inflations
of a thick rhomb, with M = m + 1, M t < n + M n φ and M n φ < M t + n
once 2 M ≤ 2 k + 1. `}
def penrose_ratio (m k : Nat)
  (big : Le (nat_add (suc. m) (suc. m)) (suc. (double k)))
  : Prod
      (PhiLt (nat_mul (penrose_counts (suc. k) .fst) (suc. m), zero.)
         (penrose_counts (suc. k) .snd,
          nat_mul (penrose_counts (suc. k) .snd) (suc. m)))
      (PhiLt (zero., nat_mul (penrose_counts (suc. k) .snd) (suc. m))
         (nat_add (nat_mul (penrose_counts (suc. k) .fst) (suc. m))
            (penrose_counts (suc. k) .snd),
          zero.))
  ≔
  let c ≔ penrose_counts_fib (suc. k) in
  let r ≔ fib_ratio m (double k) big in
  (phi_lt_rw
     (nat_mul (fib (suc. (suc. (suc. (double k))))) (suc. m), zero.)
     (nat_mul (penrose_counts (suc. k) .fst) (suc. m), zero.)
     (fib (suc. (suc. (double k))),
      nat_mul (fib (suc. (suc. (double k)))) (suc. m))
     (penrose_counts (suc. k) .snd,
      nat_mul (penrose_counts (suc. k) .snd) (suc. m))
     (refl (x ↦ nat_mul x (suc. m))
        (inv Nat (penrose_counts (suc. k) .fst)
           (fib (suc. (suc. (suc. (double k))))) (c .fst)),
      zero.)
     (inv Nat (penrose_counts (suc. k) .snd) (fib (suc. (suc. (double k))))
        (c .snd),
      refl (x ↦ nat_mul x (suc. m))
        (inv Nat (penrose_counts (suc. k) .snd)
           (fib (suc. (suc. (double k)))) (c .snd))) (r .fst),
   phi_lt_rw (zero., nat_mul (fib (suc. (suc. (double k)))) (suc. m))
     (zero., nat_mul (penrose_counts (suc. k) .snd) (suc. m))
     (nat_add (nat_mul (fib (suc. (suc. (suc. (double k))))) (suc. m))
        (fib (suc. (suc. (double k)))),
      zero.)
     (nat_add (nat_mul (penrose_counts (suc. k) .fst) (suc. m))
        (penrose_counts (suc. k) .snd),
      zero.)
     (zero.,
      refl (x ↦ nat_mul x (suc. m))
        (inv Nat (penrose_counts (suc. k) .snd)
           (fib (suc. (suc. (double k)))) (c .snd)))
     (refl nat_add
        (refl (times_suc m)
           (inv Nat (penrose_counts (suc. k) .fst)
              (fib (suc. (suc. (suc. (double k))))) (c .fst)))
        (inv Nat (penrose_counts (suc. k) .snd)
           (fib (suc. (suc. (double k)))) (c .snd)),
      zero.) (r .snd))

{` Area n + t φ in units of the thin rhomb: inflation multiplies it by
φ², and φ² is a root of λ² − 3 λ + 1. `}
def area (p : Prod Nat Nat) : NPhi ≔ (p .snd, p .fst)

def area_after_inflation (p : Prod Nat Nat)
  : Id NPhi (area (penrose_step p)) (np_phi (np_phi (area p)))
  ≔ (
  nat_add_comm (p .fst) (p .snd),
  nat_add_assoc (p .fst) (p .snd) (p .fst))

def phi_squared_root
  : Id NPhi (np_add (np_phi_pow 4 (1, 0)) (1, 0))
      (np_scale 3 (np_phi_pow 2 (1, 0)))
  ≔ refl _

{` Z[ζ]: sums, multiples and products of elements of Vec4. `}
def zadd (u v : Vec4) : Vec4 ≔ (
  x0 ≔ int_add (u .x0) (v .x0),
  x1 ≔ int_add (u .x1) (v .x1),
  x2 ≔ int_add (u .x2) (v .x2),
  x3 ≔ int_add (u .x3) (v .x3))

def zsub (u v : Vec4) : Vec4 ≔ (
  x0 ≔ int_sub (u .x0) (v .x0),
  x1 ≔ int_sub (u .x1) (v .x1),
  x2 ≔ int_sub (u .x2) (v .x2),
  x3 ≔ int_sub (u .x3) (v .x3))

def zscale (a : Int) (v : Vec4) : Vec4 ≔ (
  x0 ≔ int_mul a (v .x0),
  x1 ≔ int_mul a (v .x1),
  x2 ≔ int_mul a (v .x2),
  x3 ≔ int_mul a (v .x3))

def zmul (u v : Vec4) : Vec4
  ≔ zadd (zscale (u .x0) v)
      (zadd (zscale (u .x1) (zeta_mul v))
         (zadd (zscale (u .x2) (zeta_mul (zeta_mul v)))
            (zscale (u .x3) (zeta_mul (zeta_mul (zeta_mul v))))))

def zpow (k : Nat) : Vec4 ≔ iterate_fn Vec4 zeta_mul k unit0

def golden : Vec4 ≔ (
  x0 ≔ pos. 0,
  x1 ≔ pos. 0,
  x2 ≔ negsuc. 0,
  x3 ≔ negsuc. 0)

def golden_is_minus_sum
  : Id Vec4 golden (zsub (zpow 0) (zadd (zpow 0) (zadd (zpow 2) (zpow 3))))
  ≔ refl _

def golden_square : Id Vec4 (zmul golden golden) (zadd golden unit0)
  ≔ refl _

def area_ratio
  : Id Vec4 (zsub (zpow 1) (zpow 4)) (zmul golden (zsub (zpow 2) (zpow 3)))
  ≔ refl _

def trace_root
  : Id Vec4
      (zadd (zmul (zadd (zpow 1) (zpow 4)) (zadd (zpow 1) (zpow 4)))
         (zadd (zpow 1) (zpow 4))) unit0
  ≔ refl _

def trace_golden
  : Id Vec4 (zadd (zpow 1) (zpow 4)) (zsub golden unit0)
  ≔ refl _
