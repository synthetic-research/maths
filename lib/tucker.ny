{` The octahedral Tucker lemma, with a proof after Freund and Todd.

Sign vectors of length N are maps Fin N → Option Bool, none standing
for 0. A label (i, b) in Label m stands for +(i + 1) when b is true and
for −(i + 1) when it is false, so Label m holds ±1, …, ±m, and label_neg
changes the sign. A sign vector y extends x (SvExtends) when it agrees
with x wherever x is nonzero.

tucker_octahedral: let λ give each sign vector of length N = m + 1 a
label in ±1, …, ±(N − 1), with λ(−x) = −λ(x) for every nonzero x. Then
some nonzero x and some y extending x have λ(y) = −λ(x). The value of λ
at 0 is never used.

tucker_ball, the ball form: let λ give each sign vector of length N,
including 0, a label in ±1, …, ±N, with λ(−x) = −λ(x) for every nonzero
x. Then some x and some y extending x have λ(y) = −λ(x). The octahedral
form follows by giving 0 the label +N (octa_label), which no nonzero
vector gets, so that neither vector of the pair is 0.

The proof is Freund and Todd's argument (Robert M. Freund and Michael
J. Todd, A constructive proof of Tucker's combinatorial lemma, Journal of
Combinatorial Theory, Series A 30 (1981) 321–325), restated on flags. A
flag of length k sets k coordinates one at a time, and its prefixes form
a chain 0 = x₀ ≺ x₁ ≺ … ≺ x_k. It is stored as a map that gives each
coordinate it sets the step, as a rank, and the sign. A code is a flag
together with a door: a position j ≤ k of a nonempty flag, or a label to
append, on a coordinate the flag does not set. The door condition says
that the labels at positions 0, …, k, counted with multiplicity, are the
signed coordinates of the flag and one more label: the label at j, or
the label to append. Codes form a finite type with code_size N elements,
and Valid, the condition on a code, is decidable.

Two involutions act on the codes, as the identity on invalid ones.
- R goes through the door and turns round: position 0 negates the flag,
a position 0 < j < k exchanges steps j and j + 1, position k drops the
last step, and a label to append adds a step. R fixes no valid code.
- T moves to the other door of the same flag. It fixes a valid code
only at the start, the empty flag with its one door, and at a flag
whose extra label is the negative of one of its signed coordinates.
Two positions of the chain then have opposite labels.
another_fixed_point, from parity.ny, gives a code other than the start
that T fixes and R moves, and so a complementary pair.

Sharpness: with labels ±1, …, ±N, labelling each nonzero sign vector by
its first nonzero coordinate and the sign there is antipodal
(first_label_anti) and leaves no complementary edge
(first_label_no_edge). first_sign_edge applies the lemma to the
labelling that keeps only that sign. `}

import "prelude"
import "id"
import "nat"
import "arith"
import "bool"
import "fin"
import "subsets"
import "cardinality"
import "parity"

{` Sign vectors and labellings. `}
def SignVec (n : Nat) : Type ≔ Fin n → Option Bool

def sign_neg (s : Option Bool) : Option Bool ≔ match s [
| none. ↦ none.
| some. b ↦ some. (bnot b)]

def sv_neg (n : Nat) (x : SignVec n) : SignVec n ≔ i ↦ sign_neg (x i)

def sv_zero (n : Nat) : SignVec n ≔ _ ↦ none.

def Label (n : Nat) : Type ≔ Prod (Fin n) Bool

def label_neg (n : Nat) (l : Label n) : Label n ≔ (l .fst, bnot (l .snd))

def Nonzero (n : Nat) (x : SignVec n) : Type
  ≔ Pair (Fin n) (i ↦ Pair Bool (b ↦ Id (Option Bool) (x i) (some. b)))

def SvExtends (n : Nat) (x y : SignVec n) : Type
  ≔ (i : Fin n) (b : Bool) → Id (Option Bool) (x i) (some. b)
    → Id (Option Bool) (y i) (some. b)

def Antipodal (n m : Nat) (lam : SignVec n → Label m) : Type
  ≔ (x : SignVec n) → Nonzero n x
    → Id (Label m) (lam (sv_neg n x)) (label_neg m (lam x))

def Complementary (n m : Nat) (lam : SignVec n → Label m) : Type ≔ sig (
  low : SignVec n,
  high : SignVec n,
  below : SvExtends n low high,
  opposite : Id (Label m) (lam high) (label_neg m (lam low)) )

{` Tests as booleans. `}
def le_b (m i : Nat) : Bool ≔ decide (Le m i) (Not (Le m i)) (le_dec m i)

def bool_dec (a b : Bool) : Dec (Id Bool a b) ≔ match a, b [
| true., true. ↦ inl. true.
| true., false. ↦ inr. (e ↦ no_true_eq_false e)
| false., true. ↦ inr. (e ↦ no_false_eq_true e)
| false., false. ↦ inl. false.]

def label_dec (n : Nat) (l l' : Label n) : Dec (Id (Label n) l l')
  ≔ match fin_dec n (l .fst) (l' .fst) [
| inl. e ↦ match bool_dec (l .snd) (l' .snd) [
  | inl. f ↦ inl. (e, f)
  | inr. nf ↦ inr. (g ↦ nf (g .snd))]
| inr. ne ↦ inr. (g ↦ ne (g .fst))]

def label_eqb (n : Nat) (l l' : Label n) : Bool
  ≔ decide (Id (Label n) l l') (Not (Id (Label n) l l')) (label_dec n l l')

{` Flags. A flag gives each coordinate either nothing or a rank and a
sign: the coordinate of rank q is set at step q + 1. The prefix at i
keeps the coordinates set in the first i steps. `}
def Entry (n : Nat) : Type ≔ Option (Prod (Fin n) Bool)

def FlagMap (n : Nat) : Type ≔ Fin n → Entry n

def flag_empty (n : Nat) : FlagMap n ≔ _ ↦ none.

def rank_lt (n : Nat) (q : Fin n) (i : Nat) : Bool
  ≔ le_b (suc. (fin_val n q)) i

def entry_at (n : Nat) (i : Nat) (o : Entry n) : Option Bool ≔ match o [
| none. ↦ none.
| some. qb ↦
    bool_case (Option Bool) (rank_lt n (qb .fst) i) (some. (qb .snd)) none.]

def prefix (n : Nat) (v : FlagMap n) (i : Nat) : SignVec n
  ≔ c ↦ entry_at n i (v c)

def entry_used (n : Nat) (o : Entry n) : Bool ≔ match o [
| none. ↦ false.
| some. _ ↦ true.]

def in_entry (n : Nat) (o : Entry n) (b : Bool) : Bool ≔ match o [
| none. ↦ false.
| some. qb ↦ beq (qb .snd) b]

def in_flag (n : Nat) (v : FlagMap n) (l : Label n) : Bool
  ≔ in_entry n (v (l .fst)) (l .snd)

{` Positions 0, …, k of a flag of length k, their labels, and how often
each label occurs. `}
def lab (n : Nat) (lam : SignVec n → Label n) (v : FlagMap n)
  (i : Fin (suc. n))
  : Label n
  ≔ lam (prefix n v (fin_val (suc. n) i))

def at_pos (n : Nat) (k i : Fin (suc. n)) : Bool
  ≔ le_b (fin_val (suc. n) i) (fin_val (suc. n) k)

def hit (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n) (i : Fin (suc. n))
  : Bool
  ≔ band (at_pos n k i) (label_eqb n (lab n lam v i) l)

def label_count (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n)
  : Nat
  ≔ fin_count (suc. n) (hit n lam k v l)

def count_except (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n) (j : Fin (suc. n))
  : Nat
  ≔ fin_count (suc. n) (set_remove (suc. n) j (hit n lam k v l))

def DoorCond (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (e : Label n)
  : Type
  ≔ (l : Label n)
    → Id Nat (label_count n lam k v l)
        (nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n e l)))

{` Ranks: those of the coordinates used are exactly 0, …, k − 1, each
once. `}
def HasRank (n : Nat) (o : Entry n) (q : Fin n) : Type ≔ match o [
| none. ↦ Empty
| some. qb ↦ Id (Fin n) (qb .fst) q]

def RankBelow (n : Nat) (k : Nat) (o : Entry n) : Type ≔ match o [
| none. ↦ Unit
| some. qb ↦ Le (suc. (fin_val n (qb .fst))) k]

def RanksOK (n : Nat) (k : Nat) (v : FlagMap n) : Type ≔ sig (
  below : (c : Fin n) → RankBelow n k (v c),
  inj : (c c' q : Fin n) → HasRank n (v c) q → HasRank n (v c') q
        → Id (Fin n) c c',
  onto : (q : Fin n) → Le (suc. (fin_val n q)) k
         → Pair (Fin n) (c ↦ HasRank n (v c) q) )

{` Doors and codes. A door of a flag of length k is a position j ≤ k or
a label to append. `}
def Door (n : Nat) : Type ≔ Sum (Fin (suc. n)) (Label n)

def Code (n : Nat) : Type ≔ Prod (Fin (suc. n)) (Prod (FlagMap n) (Door n))

def PosDoorOK (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n))
  : Type
  ≔ sig (
  within : Le (fin_val (suc. n) j) (fin_val (suc. n) k),
  started : Not (Id (Fin (suc. n)) k none.),
  cond : DoorCond n lam k v (lab n lam v j) )

def AppDoorOK (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (a : Label n)
  : Type
  ≔ sig (
  unused : Id (Entry n) (v (a .fst)) none.,
  cond : DoorCond n lam k v a )

def DoorOK (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n)
  : Type
  ≔ match d [
| inl. j ↦ PosDoorOK n lam k v j
| inr. a ↦ AppDoorOK n lam k v a]

def Valid (n : Nat) (lam : SignVec n → Label n) (c : Code n) : Type
  ≔ Prod (RanksOK n (fin_val (suc. n) (c .fst)) (c .snd .fst))
      (DoorOK n lam (c .fst) (c .snd .fst) (c .snd .snd))

{` Validity is decidable. `}
def none_dec (A : Type) (o : Option A) : Dec (Id (Option A) o none.)
  ≔ match o [
| none. ↦ inl. none.
| some. a ↦ inr. (e ↦ no_some_eq_none A a e)]

def has_rank_dec (n : Nat) (o : Entry n) (q : Fin n) : Dec (HasRank n o q)
  ≔ match o [ none. ↦ inr. (e ↦ e) | some. qb ↦ fin_dec n (qb .fst) q ]

def rank_below_dec (n : Nat) (k : Nat) (o : Entry n)
  : Dec (RankBelow n k o)
  ≔ match o [
| none. ↦ inl. ()
| some. qb ↦ le_dec (suc. (fin_val n (qb .fst))) k]

def ranks_ok_dec (n : Nat) (k : Nat) (v : FlagMap n) : Dec (RanksOK n k v)
  ≔ match
      fin_forall_dec n (c ↦ RankBelow n k (v c))
        (c ↦ rank_below_dec n k (v c)) [
| inr. nb ↦ inr. (h ↦ nb (h .below))
| inl. b ↦
  match
    fin_forall_dec n
      (c ↦
       (c' q : Fin n) → HasRank n (v c) q → HasRank n (v c') q
       → Id (Fin n) c c')
      (c ↦
       fin_forall_dec n
         (c' ↦
          (q : Fin n) → HasRank n (v c) q → HasRank n (v c') q
          → Id (Fin n) c c')
         (c' ↦
          fin_forall_dec n
            (q ↦ HasRank n (v c) q → HasRank n (v c') q → Id (Fin n) c c')
            (q ↦
             dec_imp (HasRank n (v c) q)
               (HasRank n (v c') q → Id (Fin n) c c')
               (has_rank_dec n (v c) q)
               (dec_imp (HasRank n (v c') q) (Id (Fin n) c c')
                  (has_rank_dec n (v c') q) (fin_dec n c c'))))) [
  | inr. ni ↦ inr. (h ↦ ni (h .inj))
  | inl. i ↦
    match
      fin_forall_dec n
        (q ↦
         Le (suc. (fin_val n q)) k → Pair (Fin n) (c ↦ HasRank n (v c) q))
        (q ↦
         dec_imp (Le (suc. (fin_val n q)) k)
           (Pair (Fin n) (c ↦ HasRank n (v c) q))
           (le_dec (suc. (fin_val n q)) k)
           (dec_pair_from_search n (c ↦ HasRank n (v c) q)
              (fin_search n (c ↦ HasRank n (v c) q)
                 (c ↦ has_rank_dec n (v c) q)))) [
    | inr. no ↦ inr. (h ↦ no (h .onto))
    | inl. o ↦ inl. (b, i, o)]]]

def bool_both (Q : Bool → Type) (qt : Q true.) (qf : Q false.) (b : Bool)
  : Q b
  ≔ match b [ true. ↦ qt | false. ↦ qf ]

def bool_forall_dec (Q : Bool → Type) (d : (b : Bool) → Dec (Q b))
  : Dec ((b : Bool) → Q b)
  ≔ match d true. [
| inl. qt ↦ match d false. [
  | inl. qf ↦ inl. (bool_both Q qt qf)
  | inr. nf ↦ inr. (h ↦ nf (h false.))]
| inr. nt ↦ inr. (h ↦ nt (h true.))]

def label_forall_dec (n : Nat) (Q : Label n → Type)
  (d : (l : Label n) → Dec (Q l))
  : Dec ((l : Label n) → Q l)
  ≔ match
      fin_forall_dec n (i ↦ (b : Bool) → Q (i, b))
        (i ↦ bool_forall_dec (b ↦ Q (i, b)) (b ↦ d (i, b))) [
| inl. h ↦ inl. (l ↦ h (l .fst) (l .snd))
| inr. nh ↦ inr. (h ↦ nh (i b ↦ h (i, b)))]

def door_cond_dec (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (e : Label n)
  : Dec (DoorCond n lam k v e)
  ≔ label_forall_dec n
      (l ↦
       Id Nat (label_count n lam k v l)
         (nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n e l))))
      (l ↦
       nat_dec (label_count n lam k v l)
         (nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n e l))))

def pos_door_dec (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n))
  : Dec (PosDoorOK n lam k v j)
  ≔ match le_dec (fin_val (suc. n) j) (fin_val (suc. n) k) [
| inr. nw ↦ inr. (h ↦ nw (h .within))
| inl. w ↦
  match dec_not (Id (Fin (suc. n)) k none.) (fin_dec (suc. n) k none.) [
  | inr. ns ↦ inr. (h ↦ ns (h .started))
  | inl. s ↦ match door_cond_dec n lam k v (lab n lam v j) [
    | inr. nc ↦ inr. (h ↦ nc (h .cond))
    | inl. c ↦ inl. (w, s, c)]]]

def app_door_dec (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (a : Label n)
  : Dec (AppDoorOK n lam k v a)
  ≔ match none_dec (Prod (Fin n) Bool) (v (a .fst)) [
| inr. nu ↦ inr. (h ↦ nu (h .unused))
| inl. u ↦ match door_cond_dec n lam k v a [
  | inr. nc ↦ inr. (h ↦ nc (h .cond))
  | inl. c ↦ inl. (u, c)]]

def door_ok_dec (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n)
  : Dec (DoorOK n lam k v d)
  ≔ match d [
| inl. j ↦ pos_door_dec n lam k v j
| inr. a ↦ app_door_dec n lam k v a]

def valid_dec (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  : Dec (Valid n lam c)
  ≔ dec_prod (RanksOK n (fin_val (suc. n) (c .fst)) (c .snd .fst))
      (DoorOK n lam (c .fst) (c .snd .fst) (c .snd .snd))
      (ranks_ok_dec n (fin_val (suc. n) (c .fst)) (c .snd .fst))
      (door_ok_dec n lam (c .fst) (c .snd .fst) (c .snd .snd))

def valid_b (n : Nat) (lam : SignVec n → Label n) (c : Code n) : Bool
  ≔ decide (Valid n lam c) (Not (Valid n lam c)) (valid_dec n lam c)

{` Moves of a flag: negating it, swapping two adjacent steps, dropping
the last step and appending a step. `}
def entry_negate (n : Nat) (o : Entry n) : Entry n ≔ match o [
| none. ↦ none.
| some. qb ↦ some. (qb .fst, bnot (qb .snd))]

def flag_negate (n : Nat) (v : FlagMap n) : FlagMap n
  ≔ c ↦ entry_negate n (v c)

def fin_next (n : Nat) (q : Fin n) : Fin n ≔ match n [
| zero. ↦ match q [ ]
| suc. n ↦ match q [
  | none. ↦ match n [ zero. ↦ none. | suc. _ ↦ some. none. ]
  | some. q ↦ some. (fin_next n q)]]

def transpose (n : Nat) (a b r : Fin n) : Fin n
  ≔ bool_case (Fin n) (fin_eqb n r a) b
      (bool_case (Fin n) (fin_eqb n r b) a r)

def entry_swap (n : Nat) (q : Fin n) (o : Entry n) : Entry n ≔ match o [
| none. ↦ none.
| some. qb ↦ some. (transpose n q (fin_next n q) (qb .fst), qb .snd)]

def flag_swap (n : Nat) (q : Fin n) (v : FlagMap n) : FlagMap n
  ≔ c ↦ entry_swap n q (v c)

def entry_drop (n : Nat) (q : Fin n) (o : Entry n) : Entry n ≔ match o [
| none. ↦ none.
| some. qb ↦ bool_case (Entry n) (fin_eqb n (qb .fst) q) none. (some. qb)]

def flag_drop (n : Nat) (q : Fin n) (v : FlagMap n) : FlagMap n
  ≔ c ↦ entry_drop n q (v c)

def flag_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  : FlagMap n
  ≔ update (Entry n) n (a .fst) (some. (r, a .snd)) v

def entry_sign (n : Nat) (o : Entry n) : Bool ≔ match o [
| none. ↦ true.
| some. qb ↦ qb .snd]

def top_label_from (n : Nat) (q : Fin n) (v : FlagMap n)
  (s : Sum (Pair (Fin n) (c ↦ HasRank n (v c) q))
         ((c : Fin n) → Not (HasRank n (v c) q)))
  : Label n
  ≔ match s [
| inl. w ↦ (w .fst, entry_sign n (v (w .fst)))
| inr. _ ↦ (q, true.)]

def top_label (n : Nat) (q : Fin n) (v : FlagMap n) : Label n
  ≔ top_label_from n q v
      (fin_search n (c ↦ HasRank n (v c) q) (c ↦ has_rank_dec n (v c) q))

def fin_inj (n : Nat) (r : Fin n) : Fin (suc. n) ≔ match n [
| zero. ↦ match r [ ]
| suc. n ↦ match r [ none. ↦ none. | some. r ↦ some. (fin_inj n r) ]]

{` The moves as codes. `}
def negate_code (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) : Code n ≔ (
  k,
  (flag_negate n v, inl. none.))

def swap_code (n : Nat) (k : Fin (suc. n)) (q : Fin n) (v : FlagMap n)
  : Code n
  ≔ (k, (flag_swap n q v, inl. (some. q)))

def drop_code (n : Nat) (q : Fin n) (v : FlagMap n) : Code n ≔ (
  fin_inj n q,
  (flag_drop n q v, inr. (top_label n q v)))

def append_code (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  : Code n
  ≔ (some. r, (flag_append n r a v, inl. (some. r)))

{` R: move through the door and turn round. `}
def r_pos (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (j : Fin (suc. n))
  : Code n
  ≔ match j [
| none. ↦ negate_code n k v
| some. q ↦
    bool_case (Code n) (fin_eqb (suc. n) (some. q) k) (drop_code n q v)
      (swap_code n k q v)]

def r_app_from (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (a : Label n)
  (d : Dec (Le (suc. (fin_val (suc. n) k)) n))
  : Code n
  ≔ match d [
| inl. h ↦ append_code n (fin_of_lt n (fin_val (suc. n) k) h) a v
| inr. _ ↦ (k, (v, inr. a))]

def r_door (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (d : Door n)
  : Code n
  ≔ match d [
| inl. j ↦ r_pos n k v j
| inr. a ↦ r_app_from n k v a (le_dec (suc. (fin_val (suc. n) k)) n)]

def r_move (n : Nat) (c : Code n) : Code n
  ≔ r_door n (c .fst) (c .snd .fst) (c .snd .snd)

def tucker_r (n : Nat) (lam : SignVec n → Label n) (c : Code n) : Code n
  ≔ bool_case (Code n) (valid_b n lam c) (r_move n c) c

{` T: the other door of the same flag. `}
def Search (m : Nat) (f : Fin m → Bool) : Type
  ≔ Sum (Pair (Fin m) (i ↦ Id Bool (f i) true.))
      ((i : Fin m) → Not (Id Bool (f i) true.))

def search (m : Nat) (f : Fin m → Bool) : Search m f
  ≔ fin_search m (i ↦ Id Bool (f i) true.) (i ↦ bool_true_dec (f i))

def other_pos (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n))
  : Fin (suc. n) → Bool
  ≔ set_remove (suc. n) j (hit n lam k v (lab n lam v j))

def t_pos_from (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n))
  (s : Search (suc. n) (other_pos n lam k v j))
  : Code n
  ≔ match s [
| inl. w ↦ (k, (v, inl. (w .fst)))
| inr. _ ↦
    bool_case (Code n) (entry_used n (v (lab n lam v j .fst)))
      (k, (v, inl. j)) (k, (v, inr. (lab n lam v j)))]

def t_app_from (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (a : Label n) (s : Search (suc. n) (hit n lam k v a))
  : Code n
  ≔ match s [
| inl. w ↦ (k, (v, inl. (w .fst)))
| inr. _ ↦ (k, (v, inr. a))]

def t_door (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n)
  : Code n
  ≔ match d [
| inl. j ↦ t_pos_from n lam k v j (search (suc. n) (other_pos n lam k v j))
| inr. a ↦
    bool_case (Code n) (fin_eqb (suc. n) k none.) (k, (v, inr. a))
      (t_app_from n lam k v a (search (suc. n) (hit n lam k v a)))]

def t_move (n : Nat) (lam : SignVec n → Label n) (c : Code n) : Code n
  ≔ t_door n lam (c .fst) (c .snd .fst) (c .snd .snd)

def tucker_t (n : Nat) (lam : SignVec n → Label n) (c : Code n) : Code n
  ≔ bool_case (Code n) (valid_b n lam c) (t_move n lam c) c

{` The empty flag, with its one door. `}
def start_code (n : Nat) (lam : SignVec n → Label n) : Code n ≔ (
  none.,
  (flag_empty n, inr. (lam (sv_zero n))))

{` The number of codes. `}
def bool_fin (b : Bool) : Fin 2 ≔ match b [
| false. ↦ none.
| true. ↦ some. none.]

def card_bool : Card Bool 2 ≔ (
  bool_fin,
  (x y ↦ match x, y [
   | true., true. ↦ _ ↦ true.
   | true., false. ↦ e ↦ match no_some_eq_none (Fin 1) none. e [ ]
   | false., true. ↦ e ↦ match no_none_eq_some (Fin 1) none. e [ ]
   | false., false. ↦ _ ↦ false.],
   y ↦ match y [
   | none. ↦ (false., none.)
   | some. z ↦ match z [
     | none. ↦ (true., some. none.)
     | some. e ↦ match e [ ]]]))

def option_fin (A : Type) (k : Nat) (f : A → Fin k) (o : Option A)
  : Fin (suc. k)
  ≔ match o [ none. ↦ none. | some. a ↦ some. (f a) ]

def card_option (A : Type) (k : Nat) (ca : Card A k)
  : Card (Option A) (suc. k)
  ≔ (
  option_fin A k (ca .fst),
  (x y ↦ match x, y [
   | none., none. ↦ _ ↦ none.
   | none., some. b ↦ e ↦ match no_none_eq_some (Fin k) (ca .fst b) e [ ]
   | some. a, none. ↦ e ↦ match no_some_eq_none (Fin k) (ca .fst a) e [ ]
   | some. a, some. b ↦ e ↦
       some.
         (ca
          .snd
          .fst a b (some_injective (Fin k) (ca .fst a) (ca .fst b) e))],
   y ↦ match y [
   | none. ↦ (none., none.)
   | some. z ↦ (some. (ca .snd .snd z .fst), some. (ca .snd .snd z .snd))]))

def card_label (n : Nat) : Card (Label n) (nat_mul n 2)
  ≔ card_prod (Fin n) Bool n 2 (card_fin n) card_bool

def code_size (n : Nat) : Nat
  ≔ nat_mul (suc. n)
      (nat_mul (npow (suc. (nat_mul n 2)) n)
         (nat_add (suc. n) (nat_mul n 2)))

def card_code (n : Nat) : Card (Code n) (code_size n)
  ≔ card_prod (Fin (suc. n)) (Prod (FlagMap n) (Door n)) (suc. n)
      (nat_mul (npow (suc. (nat_mul n 2)) n)
         (nat_add (suc. n) (nat_mul n 2))) (card_fin (suc. n))
      (card_prod (FlagMap n) (Door n) (npow (suc. (nat_mul n 2)) n)
         (nat_add (suc. n) (nat_mul n 2))
         (card_pow (Entry n) (suc. (nat_mul n 2)) n
            (card_option (Prod (Fin n) Bool) (nat_mul n 2) (card_label n)))
         (card_sum (Fin (suc. n)) (Label n) (suc. n) (nat_mul n 2)
            (card_fin (suc. n)) (card_label n)))

{` Lemmas on booleans and tests. `}
def bool_cases (b : Bool) : Sum (Id Bool b true.) (Id Bool b false.)
  ≔ match b [ true. ↦ inl. true. | false. ↦ inr. false. ]

def bool_case_true (A : Type) (b : Bool) (x y : A) (h : Id Bool b true.)
  : Id A (bool_case A b x y) x
  ≔ ap (c ↦ bool_case A c x y) h

def bool_case_false (A : Type) (b : Bool) (x y : A) (h : Id Bool b false.)
  : Id A (bool_case A b x y) y
  ≔ ap (c ↦ bool_case A c x y) h

def dec_true (A : Type) (d : Dec A)
  (h : Id Bool (decide A (Not A) d) true.)
  : A
  ≔ decide_sound A (Not A) d (is_true_from_id (decide A (Not A) d) h)

def decide_iff (A B : Type) (da : Dec A) (db : Dec B) (to : A → B)
  (fro : B → A)
  : Id Bool (decide A (Not A) da) (decide B (Not B) db)
  ≔ match da [
| inl. a ↦ match db [ inl. _ ↦ true. | inr. nb ↦ match nb (to a) [ ] ]
| inr. na ↦ match db [ inl. b ↦ match na (fro b) [ ] | inr. _ ↦ false. ]]

def band_ext (a a' b b' : Bool) (ea : Id Bool a a')
  (eb : Id Bool a true. → Id Bool b b')
  : Id Bool (band a b) (band a' b')
  ≔ match a [
| true. ↦ cat Bool b b' (band a' b') (eb true.) (ap (x ↦ band x b') ea)
| false. ↦ ap (x ↦ band x b') ea]

def le_b_true (m i : Nat) (h : Le m i) : Id Bool (le_b m i) true.
  ≔ decide_yes (Le m i) (le_dec m i) h

def le_b_false (m i : Nat) (h : Not (Le m i)) : Id Bool (le_b m i) false.
  ≔ decide_no (Le m i) (le_dec m i) h

def le_from_le_b (m i : Nat) (h : Id Bool (le_b m i) true.) : Le m i
  ≔ dec_true (Le m i) (le_dec m i) h

def lt_from_le_ne (m p : Nat) (h : Le m p) (ne : Not (Id Nat m p))
  : Le (suc. m) p
  ≔ match le_lt_or_eq m p h [ inl. lt ↦ lt | inr. e ↦ match ne e [ ] ]

{` Below suc p and not suc p, or below p: the same. `}
def le_b_suc (m p : Nat) (ne : Not (Id Nat m (suc. p)))
  : Id Bool (le_b m (suc. p)) (le_b m p)
  ≔ decide_iff (Le m (suc. p)) (Le m p) (le_dec m (suc. p)) (le_dec m p)
      (h ↦ lt_from_le_ne m (suc. p) h ne)
      (h ↦ le_trans m p (suc. p) h (le_suc p))

def le_b_shift (m i : Nat) (ne : Not (Id Nat i (suc. m)))
  : Id Bool (le_b (suc. (suc. m)) i) (le_b (suc. m) i)
  ≔ decide_iff (Le (suc. (suc. m)) i) (Le (suc. m) i)
      (le_dec (suc. (suc. m)) i) (le_dec (suc. m) i)
      (h ↦ le_trans (suc. m) (suc. (suc. m)) i (le_suc (suc. m)) h)
      (h ↦ lt_from_le_ne (suc. m) i h (e ↦ ne (inv Nat (suc. m) i e)))

def label_eqb_true (n : Nat) (l l' : Label n) (e : Id (Label n) l l')
  : Id Bool (label_eqb n l l') true.
  ≔ decide_yes (Id (Label n) l l') (label_dec n l l') e

def label_eqb_false (n : Nat) (l l' : Label n)
  (ne : Not (Id (Label n) l l'))
  : Id Bool (label_eqb n l l') false.
  ≔ decide_no (Id (Label n) l l') (label_dec n l l') ne

def id_from_label_eqb (n : Nat) (l l' : Label n)
  (h : Id Bool (label_eqb n l l') true.)
  : Id (Label n) l l'
  ≔ dec_true (Id (Label n) l l') (label_dec n l l') h

def label_neg_neg (n : Nat) (l : Label n)
  : Id (Label n) (label_neg n (label_neg n l)) l
  ≔ (refl (l .fst), bnot_bnot (l .snd))

def label_neg_ne (n : Nat) (l : Label n)
  : Not (Id (Label n) l (label_neg n l))
  ≔ e ↦
    no_bnot_eq_self (l .snd) (inv Bool (l .snd) (bnot (l .snd)) (e .snd))

def label_eqb_neg (n : Nat) (x l : Label n)
  : Id Bool (label_eqb n (label_neg n x) l) (label_eqb n x (label_neg n l))
  ≔ decide_iff (Id (Label n) (label_neg n x) l)
      (Id (Label n) x (label_neg n l)) (label_dec n (label_neg n x) l)
      (label_dec n x (label_neg n l))
      (e ↦
       cat (Label n) x (label_neg n (label_neg n x)) (label_neg n l)
         (inv (Label n) (label_neg n (label_neg n x)) x (label_neg_neg n x))
         (ap (label_neg n) e))
      (e ↦
       cat (Label n) (label_neg n x) (label_neg n (label_neg n l)) l
         (ap (label_neg n) e) (label_neg_neg n l))

def beq_true (a b : Bool) (h : Id Bool (beq a b) true.) : Id Bool a b
  ≔ id_from_beq a b (is_true_from_id (beq a b) h)

def beq_bnot_left (x b : Bool) : Id Bool (beq (bnot x) b) (beq x (bnot b))
  ≔ match x, b [
| true., true. ↦ false.
| true., false. ↦ true.
| false., true. ↦ true.
| false., false. ↦ false.]

def beq_flip (x b : Bool) (h : Id Bool (beq x b) false.)
  : Id Bool (beq x (bnot b)) true.
  ≔ match x, b [
| true., true. ↦ absurd (Id Bool false. true.) (no_true_eq_false h)
| true., false. ↦ true.
| false., true. ↦ true.
| false., false. ↦ absurd (Id Bool false. true.) (no_true_eq_false h)]

def label_eqb_same_fst (n : Nat) (c : Fin n) (b : Bool) (l : Label n)
  (e : Id (Fin n) (l .fst) c)
  : Id Bool (label_eqb n (c, b) l) (beq b (l .snd))
  ≔ bool_id_from_imp (label_eqb n (c, b) l) (beq b (l .snd))
      (h ↦
       id_from_is_true (beq b (l .snd))
         (beq_from_id b (l .snd) (id_from_label_eqb n (c, b) l h .snd)))
      (h ↦
       label_eqb_true n (c, b) l
         (inv (Fin n) (l .fst) c e, beq_true b (l .snd) h))

def label_eqb_diff_fst (n : Nat) (l l' : Label n)
  (ne : Not (Id (Fin n) (l .fst) (l' .fst)))
  : Id Bool (label_eqb n l l') false.
  ≔ label_eqb_false n l l' (g ↦ ne (g .fst))

def bool_nat_le_one (b : Bool) : Le (bool_nat b) 1 ≔ match b [
| true. ↦ ()
| false. ↦ ()]

def sum_is_inl (A B : Type) (s : Sum A B) : Bool ≔ match s [
| inl. _ ↦ true.
| inr. _ ↦ false.]

def no_inl_eq_inr (A B : Type) (a : A) (b : B)
  (e : Id (Sum A B) (inl. a) (inr. b))
  : Empty
  ≔ no_true_eq_false (ap (sum_is_inl A B) e)

def sum_left_or (A B : Type) (d : A) (s : Sum A B) : A ≔ match s [
| inl. a ↦ a
| inr. _ ↦ d]

def inl_injective (A B : Type) (x y : A)
  (e : Id (Sum A B) (inl. x) (inl. y))
  : Id A x y
  ≔ ap (sum_left_or A B x) e

{` Counting. `}
def count_split_away (m : Nat) (f : Fin m → Bool) (j : Fin m)
  (fl : Id Bool (f j) false.) (r : Fin m)
  : Id Nat (bool_nat (f r)) (bool_nat (set_remove m j f r))
  ≔ match fin_dec m r j [
| inl. e ↦
    cat Nat (bool_nat (f r)) zero. (bool_nat (set_remove m j f r))
      (cat Nat (bool_nat (f r)) (bool_nat (f j)) zero.
         (ap (s ↦ bool_nat (f s)) e) (ap bool_nat fl))
      (inv Nat (bool_nat (set_remove m j f r)) zero.
         (ap bool_nat (set_remove_at_self m j r f e (fin_dec m r j))))
| inr. ne ↦
    inv Nat (bool_nat (set_remove m j f r)) (bool_nat (f r))
      (ap bool_nat (set_remove_other m j r f ne))]

def count_split (m : Nat) (f : Fin m → Bool) (j : Fin m)
  : Id Nat (fin_count m f)
      (nat_add (bool_nat (f j)) (fin_count m (set_remove m j f)))
  ≔ match bool_cases (f j) [
| inl. t ↦ calc
    fin_count m f
    = suc. (fin_count m (set_remove m j f))
        by fin_count_remove m f j t
    = nat_add 1 (fin_count m (set_remove m j f))
        by ← nat_add_one_left (fin_count m (set_remove m j f))
    = nat_add (bool_nat (f j)) (fin_count m (set_remove m j f))
        by ← ap (b ↦ nat_add (bool_nat b) (fin_count m (set_remove m j f)))
               t ∎
| inr. fl ↦ calc
    fin_count m f
    = fin_count m (set_remove m j f)
        by fin_sum_ext m (r ↦ bool_nat (f r))
             (r ↦ bool_nat (set_remove m j f r))
             (count_split_away m f j fl)
    = nat_add zero. (fin_count m (set_remove m j f))
        by ← nat_add_zero_left (fin_count m (set_remove m j f))
    = nat_add (bool_nat (f j)) (fin_count m (set_remove m j f))
        by ← ap (b ↦ nat_add (bool_nat b) (fin_count m (set_remove m j f)))
               fl ∎]

def count_pos (m : Nat) (f : Fin m → Bool) (x : Fin m)
  (fx : Id Bool (f x) true.)
  : Le 1 (fin_count m f)
  ≔ le_from_id (bool_nat (f x)) 1 (fin_count m f) (ap bool_nat fx)
      (le_fin_sum m (r ↦ bool_nat (f r)) x)

def count_unique (m : Nat) (f : Fin m → Bool) (h : Le (fin_count m f) 1)
  (x y : Fin m) (fx : Id Bool (f x) true.) (fy : Id Bool (f y) true.)
  : Id (Fin m) x y
  ≔ match fin_dec m x y [
| inl. e ↦ e
| inr. ne ↦
    absurd (Id (Fin m) x y)
      (le_trans 1 (fin_count m (set_remove m x f)) zero.
         (count_pos m (set_remove m x f) y
            (cat Bool (set_remove m x f y) (f y) true.
               (set_remove_other m x y f (e ↦ ne (inv (Fin m) y x e))) fy))
         (le_from_id (fin_count m f)
            (suc. (fin_count m (set_remove m x f))) 1
            (fin_count_remove m f x fx) h))]

def count_zero_from_none (m : Nat) (f : Fin m → Bool)
  (h : (i : Fin m) → Not (Id Bool (f i) true.))
  : Id Nat (fin_count m f) zero.
  ≔ cat Nat (fin_count m f) (fin_sum m (vzero m)) zero.
      (fin_sum_ext m (r ↦ bool_nat (f r)) (vzero m)
         (r ↦ ap bool_nat (bool_false_from_not_true (f r) (h r))))
      (fin_sum_zero m)

def except_ext_at (m : Nat) (f g : Fin m → Bool) (j : Fin m)
  (h : (i : Fin m) → Not (Id (Fin m) i j) → Id Bool (f i) (g i))
  (i : Fin m)
  : Id Bool (set_remove m j f i) (set_remove m j g i)
  ≔ match fin_dec m i j [
| inl. e ↦
    cat Bool (set_remove m j f i) false. (set_remove m j g i)
      (set_remove_at_self m j i f e (fin_dec m i j))
      (inv Bool (set_remove m j g i) false.
         (set_remove_at_self m j i g e (fin_dec m i j)))
| inr. ne ↦
    cat Bool (set_remove m j f i) (f i) (set_remove m j g i)
      (set_remove_other m j i f ne)
      (cat Bool (f i) (g i) (set_remove m j g i) (h i ne)
         (inv Bool (set_remove m j g i) (g i) (set_remove_other m j i g ne)))]

def count_except_ext (m : Nat) (f g : Fin m → Bool) (j : Fin m)
  (h : (i : Fin m) → Not (Id (Fin m) i j) → Id Bool (f i) (g i))
  : Id Nat (fin_count m (set_remove m j f))
      (fin_count m (set_remove m j g))
  ≔ fin_sum_ext m (i ↦ bool_nat (set_remove m j f i))
      (i ↦ bool_nat (set_remove m j g i))
      (i ↦ ap bool_nat (except_ext_at m f g j h i))

{` Hits and door conditions. `}
def hit_at (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n) (j : Fin (suc. n))
  (hj : Le (fin_val (suc. n) j) (fin_val (suc. n) k))
  : Id Bool (hit n lam k v l j) (label_eqb n (lab n lam v j) l)
  ≔ ap (b ↦ band b (label_eqb n (lab n lam v j) l))
      (le_b_true (fin_val (suc. n) j) (fin_val (suc. n) k) hj)

def within_from_hit (n : Nat) (lam : SignVec n → Label n)
  (k : Fin (suc. n)) (v : FlagMap n) (l : Label n) (i : Fin (suc. n))
  (h : Id Bool (hit n lam k v l i) true.)
  : Le (fin_val (suc. n) i) (fin_val (suc. n) k)
  ≔ le_from_le_b (fin_val (suc. n) i) (fin_val (suc. n) k)
      (band_fst (at_pos n k i) (label_eqb n (lab n lam v i) l) h)

def lab_from_hit (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n) (i : Fin (suc. n))
  (h : Id Bool (hit n lam k v l i) true.)
  : Id (Label n) (lab n lam v i) l
  ≔ id_from_label_eqb n (lab n lam v i) l
      (band_snd (at_pos n k i) (label_eqb n (lab n lam v i) l) h)

def hit_from (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n) (i : Fin (suc. n))
  (hi : Le (fin_val (suc. n) i) (fin_val (suc. n) k))
  (e : Id (Label n) (lab n lam v i) l)
  : Id Bool (hit n lam k v l i) true.
  ≔ cat Bool (hit n lam k v l i) (label_eqb n (lab n lam v i) l) true.
      (hit_at n lam k v l i hi) (label_eqb_true n (lab n lam v i) l e)

def count_at (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n) (j : Fin (suc. n))
  (hj : Le (fin_val (suc. n) j) (fin_val (suc. n) k))
  : Id Nat (label_count n lam k v l)
      (nat_add (bool_nat (label_eqb n (lab n lam v j) l))
         (count_except n lam k v l j))
  ≔ cat Nat (label_count n lam k v l)
      (nat_add (bool_nat (hit n lam k v l j)) (count_except n lam k v l j))
      (nat_add (bool_nat (label_eqb n (lab n lam v j) l))
         (count_except n lam k v l j))
      (count_split (suc. n) (hit n lam k v l) j)
      (ap (b ↦ nat_add (bool_nat b) (count_except n lam k v l j))
         (hit_at n lam k v l j hj))

def except_from_door (n : Nat) (lam : SignVec n → Label n)
  (k : Fin (suc. n)) (v : FlagMap n) (j : Fin (suc. n))
  (hj : Le (fin_val (suc. n) j) (fin_val (suc. n) k))
  (h : DoorCond n lam k v (lab n lam v j)) (l : Label n)
  : Id Nat (count_except n lam k v l j) (bool_nat (in_flag n v l))
  ≔ nat_add_cancel_left (bool_nat (label_eqb n (lab n lam v j) l))
      (count_except n lam k v l j) (bool_nat (in_flag n v l))
      (calc
         nat_add (bool_nat (label_eqb n (lab n lam v j) l))
           (count_except n lam k v l j)
         = label_count n lam k v l
             by ← count_at n lam k v l j hj
         = nat_add (bool_nat (in_flag n v l))
             (bool_nat (label_eqb n (lab n lam v j) l))
             by h l
         = nat_add (bool_nat (label_eqb n (lab n lam v j) l))
             (bool_nat (in_flag n v l))
             by nat_add_comm (bool_nat (in_flag n v l))
                  (bool_nat (label_eqb n (lab n lam v j) l)) ∎)

def door_from_except (n : Nat) (lam : SignVec n → Label n)
  (k : Fin (suc. n)) (v : FlagMap n) (j : Fin (suc. n))
  (hj : Le (fin_val (suc. n) j) (fin_val (suc. n) k))
  (h : (l : Label n)
       → Id Nat (count_except n lam k v l j) (bool_nat (in_flag n v l)))
  : DoorCond n lam k v (lab n lam v j)
  ≔ l ↦ calc
  label_count n lam k v l
  = nat_add (bool_nat (label_eqb n (lab n lam v j) l))
      (count_except n lam k v l j)
      by count_at n lam k v l j hj
  = nat_add (bool_nat (label_eqb n (lab n lam v j) l))
      (bool_nat (in_flag n v l))
      by ap (nat_add (bool_nat (label_eqb n (lab n lam v j) l))) (h l)
  = nat_add (bool_nat (in_flag n v l))
      (bool_nat (label_eqb n (lab n lam v j) l))
      by nat_add_comm (bool_nat (label_eqb n (lab n lam v j) l))
           (bool_nat (in_flag n v l)) ∎

def door_cond_rw (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (e e' : Label n) (p : Id (Label n) e e')
  (h : DoorCond n lam k v e)
  : DoorCond n lam k v e'
  ≔ tr (Label n) (DoorCond n lam k v) e e' p h

def count_self (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (e : Label n) (h : DoorCond n lam k v e)
  (out : Id Bool (in_flag n v e) false.)
  : Id Nat (label_count n lam k v e) 1
  ≔ calc
  label_count n lam k v e
  = nat_add (bool_nat (in_flag n v e)) (bool_nat (label_eqb n e e))
      by h e
  = nat_add zero. 1
      by refl (b c ↦ nat_add (bool_nat b) (bool_nat c)) out
           (label_eqb_true n e e (refl e)) ∎

{` Elements of Fin n. `}
def fin_val_next (n : Nat) (q : Fin n)
  (h : Le (suc. (suc. (fin_val n q))) n)
  : Id Nat (fin_val n (fin_next n q)) (suc. (fin_val n q))
  ≔ match n [
| zero. ↦ match q [ ]
| suc. n ↦ match q [
  | none. ↦ match n [ zero. ↦ match h [ ] | suc. _ ↦ refl (1 : Nat) ]
  | some. q ↦ suc. (fin_val_next n q h)]]

def next_ne (n : Nat) (q : Fin n) (h : Le (suc. (suc. (fin_val n q))) n)
  : Not (Id (Fin n) (fin_next n q) q)
  ≔ e ↦
    nat_neq_suc (fin_val n q)
      (cat Nat (fin_val n q) (fin_val n (fin_next n q))
         (suc. (fin_val n q))
         (inv Nat (fin_val n (fin_next n q)) (fin_val n q)
            (ap (fin_val n) e)) (fin_val_next n q h))

def fin_val_inj (n : Nat) (r : Fin n)
  : Id Nat (fin_val (suc. n) (fin_inj n r)) (fin_val n r)
  ≔ match n [
| zero. ↦ match r [ ]
| suc. n ↦ match r [
  | none. ↦ refl (zero. : Nat)
  | some. r ↦ suc. (fin_val_inj n r)]]

def fin_zero (n : Nat) : Fin n → Fin n ≔ match n [
| zero. ↦ c ↦ match c [ ]
| suc. _ ↦ _ ↦ none.]

def fin_val_zero (n : Nat)
  : (c : Fin n) → Id Nat (fin_val n (fin_zero n c)) zero.
  ≔ match n [ zero. ↦ c ↦ match c [ ] | suc. _ ↦ _ ↦ zero. ]

def fin_ne_from_val (n : Nat) (i j : Fin n)
  (ne : Not (Id Nat (fin_val n i) (fin_val n j)))
  : Not (Id (Fin n) i j)
  ≔ e ↦ ne (ap (fin_val n) e)

def val_ne_from_fin (n : Nat) (i j : Fin n) (ne : Not (Id (Fin n) i j))
  : Not (Id Nat (fin_val n i) (fin_val n j))
  ≔ e ↦ ne (fin_val_injective n i j e)

def transpose_left (n : Nat) (a b : Fin n)
  : Id (Fin n) (transpose n a b a) b
  ≔ bool_case_true (Fin n) (fin_eqb n a a) b
      (bool_case (Fin n) (fin_eqb n a b) a a)
      (fin_eqb_from_id n a a (refl a))

def transpose_right (n : Nat) (a b : Fin n) (ne : Not (Id (Fin n) b a))
  : Id (Fin n) (transpose n a b b) a
  ≔ cat (Fin n) (transpose n a b b) (bool_case (Fin n) (fin_eqb n b b) a b)
      a
      (bool_case_false (Fin n) (fin_eqb n b a) b
         (bool_case (Fin n) (fin_eqb n b b) a b) (fin_eqb_from_ne n b a ne))
      (bool_case_true (Fin n) (fin_eqb n b b) a b
         (fin_eqb_from_id n b b (refl b)))

def transpose_other (n : Nat) (a b r : Fin n) (na : Not (Id (Fin n) r a))
  (nb : Not (Id (Fin n) r b))
  : Id (Fin n) (transpose n a b r) r
  ≔ cat (Fin n) (transpose n a b r) (bool_case (Fin n) (fin_eqb n r b) a r)
      r
      (bool_case_false (Fin n) (fin_eqb n r a) b
         (bool_case (Fin n) (fin_eqb n r b) a r) (fin_eqb_from_ne n r a na))
      (bool_case_false (Fin n) (fin_eqb n r b) a r
         (fin_eqb_from_ne n r b nb))

def transpose_invol (n : Nat) (a b r : Fin n) (ne : Not (Id (Fin n) b a))
  : Id (Fin n) (transpose n a b (transpose n a b r)) r
  ≔ match fin_dec n r a [
| inl. e ↦ calc
    transpose n a b (transpose n a b r)
    = transpose n a b (transpose n a b a)
        by ap (x ↦ transpose n a b (transpose n a b x)) e
    = transpose n a b b
        by ap (transpose n a b) (transpose_left n a b)
    = a
        by transpose_right n a b ne
    = r
        by inv (Fin n) r a e ∎
| inr. na ↦ match fin_dec n r b [
  | inl. e ↦ calc
      transpose n a b (transpose n a b r)
      = transpose n a b (transpose n a b b)
          by ap (x ↦ transpose n a b (transpose n a b x)) e
      = transpose n a b a
          by ap (transpose n a b) (transpose_right n a b ne)
      = b
          by transpose_left n a b
      = r
          by inv (Fin n) r b e ∎
  | inr. nb ↦
      cat (Fin n) (transpose n a b (transpose n a b r)) (transpose n a b r)
        r (ap (transpose n a b) (transpose_other n a b r na nb))
        (transpose_other n a b r na nb)]]

{` Prefixes under the moves. `}
def entry_at_zero (n : Nat) (o : Entry n)
  : Id (Option Bool) (entry_at n zero. o) none.
  ≔ match o [ none. ↦ none. | some. _ ↦ none. ]

def prefix_zero (n : Nat) (v : FlagMap n)
  : Id (SignVec n) (prefix n v zero.) (sv_zero n)
  ≔ funext (Fin n) (Option Bool) (prefix n v zero.) (sv_zero n)
      (c ↦ entry_at_zero n (v c))

def bool_case_negate (t b : Bool)
  : Id (Option Bool) (bool_case (Option Bool) t (some. (bnot b)) none.)
      (sign_neg (bool_case (Option Bool) t (some. b) none.))
  ≔ match t [
| true. ↦ refl (sign_neg (some. b))
| false. ↦ refl (sign_neg none.)]

def entry_at_negate (n : Nat) (i : Nat) (o : Entry n)
  : Id (Option Bool) (entry_at n i (entry_negate n o))
      (sign_neg (entry_at n i o))
  ≔ match o [
| none. ↦ none.
| some. qb ↦ bool_case_negate (rank_lt n (qb .fst) i) (qb .snd)]

def prefix_negate (n : Nat) (v : FlagMap n) (i : Nat)
  : Id (SignVec n) (prefix n (flag_negate n v) i) (sv_neg n (prefix n v i))
  ≔ funext (Fin n) (Option Bool) (prefix n (flag_negate n v) i)
      (sv_neg n (prefix n v i)) (c ↦ entry_at_negate n i (v c))

def rank_lt_next (n : Nat) (q : Fin n) (i : Nat)
  (hq : Le (suc. (suc. (fin_val n q))) n)
  (hi : Not (Id Nat i (suc. (fin_val n q))))
  : Id Bool (rank_lt n (fin_next n q) i) (rank_lt n q i)
  ≔ cat Bool (rank_lt n (fin_next n q) i)
      (le_b (suc. (suc. (fin_val n q))) i) (rank_lt n q i)
      (ap (m ↦ le_b (suc. m) i) (fin_val_next n q hq))
      (le_b_shift (fin_val n q) i hi)

def rank_lt_swap (n : Nat) (q r : Fin n) (i : Nat)
  (hq : Le (suc. (suc. (fin_val n q))) n)
  (hi : Not (Id Nat i (suc. (fin_val n q))))
  : Id Bool (rank_lt n (transpose n q (fin_next n q) r) i) (rank_lt n r i)
  ≔ match fin_dec n r q [
| inl. e ↦ calc
    rank_lt n (transpose n q (fin_next n q) r) i
    = rank_lt n (transpose n q (fin_next n q) q) i
        by ap (x ↦ rank_lt n (transpose n q (fin_next n q) x) i) e
    = rank_lt n (fin_next n q) i
        by ap (x ↦ rank_lt n x i) (transpose_left n q (fin_next n q))
    = rank_lt n q i
        by rank_lt_next n q i hq hi
    = rank_lt n r i
        by ← ap (x ↦ rank_lt n x i) e ∎
| inr. nq ↦ match fin_dec n r (fin_next n q) [
  | inl. e ↦ calc
      rank_lt n (transpose n q (fin_next n q) r) i
      = rank_lt n (transpose n q (fin_next n q) (fin_next n q)) i
          by ap (x ↦ rank_lt n (transpose n q (fin_next n q) x) i) e
      = rank_lt n q i
          by ap (x ↦ rank_lt n x i)
               (transpose_right n q (fin_next n q) (next_ne n q hq))
      = rank_lt n (fin_next n q) i
          by ← rank_lt_next n q i hq hi
      = rank_lt n r i
          by ← ap (x ↦ rank_lt n x i) e ∎
  | inr. nn ↦
      ap (x ↦ rank_lt n x i) (transpose_other n q (fin_next n q) r nq nn)]]

def entry_at_swap (n : Nat) (q : Fin n) (i : Nat)
  (hq : Le (suc. (suc. (fin_val n q))) n)
  (hi : Not (Id Nat i (suc. (fin_val n q)))) (o : Entry n)
  : Id (Option Bool) (entry_at n i (entry_swap n q o)) (entry_at n i o)
  ≔ match o [
| none. ↦ none.
| some. qb ↦
    ap (t ↦ bool_case (Option Bool) t (some. (qb .snd)) none.)
      (rank_lt_swap n q (qb .fst) i hq hi)]

def prefix_swap (n : Nat) (q : Fin n) (v : FlagMap n) (i : Nat)
  (hq : Le (suc. (suc. (fin_val n q))) n)
  (hi : Not (Id Nat i (suc. (fin_val n q))))
  : Id (SignVec n) (prefix n (flag_swap n q v) i) (prefix n v i)
  ≔ funext (Fin n) (Option Bool) (prefix n (flag_swap n q v) i)
      (prefix n v i) (c ↦ entry_at_swap n q i hq hi (v c))

def rank_lt_false (n : Nat) (q : Fin n) (i : Nat) (hi : Le i (fin_val n q))
  : Id Bool (rank_lt n q i) false.
  ≔ le_b_false (suc. (fin_val n q)) i
      (h ↦
       no_suc_le_self (fin_val n q)
         (le_trans (suc. (fin_val n q)) i (fin_val n q) h hi))

def entry_drop_has (n : Nat) (q : Fin n) (o : Entry n) (h : HasRank n o q)
  : Id (Entry n) (entry_drop n q o) none.
  ≔ match o [
| none. ↦ match h [ ]
| some. qb ↦
    bool_case_true (Entry n) (fin_eqb n (qb .fst) q) none. (some. qb)
      (fin_eqb_from_id n (qb .fst) q h)]

def entry_drop_keep (n : Nat) (q : Fin n) (o : Entry n)
  (h : Not (HasRank n o q))
  : Id (Entry n) (entry_drop n q o) o
  ≔ match o [
| none. ↦ none.
| some. qb ↦
    bool_case_false (Entry n) (fin_eqb n (qb .fst) q) none. (some. qb)
      (fin_eqb_from_ne n (qb .fst) q h)]

def entry_at_drop (n : Nat) (q : Fin n) (i : Nat) (hi : Le i (fin_val n q))
  (o : Entry n)
  : Id (Option Bool) (entry_at n i (entry_drop n q o)) (entry_at n i o)
  ≔ match o [
| none. ↦ none.
| some. qb ↦ match fin_dec n (qb .fst) q [
  | inl. e ↦ calc
      entry_at n i (entry_drop n q (some. qb))
      = entry_at n i none.
          by ap (entry_at n i) (entry_drop_has n q (some. qb) e)
      = bool_case (Option Bool) (rank_lt n (qb .fst) i) (some. (qb .snd))
          none.
          by ← ap (t ↦ bool_case (Option Bool) t (some. (qb .snd)) none.)
                 (rank_lt_false n (qb .fst) i
                    (le_from_id_upper i (fin_val n q) (fin_val n (qb .fst))
                       (inv Nat (fin_val n (qb .fst)) (fin_val n q)
                          (ap (fin_val n) e)) hi)) ∎
  | inr. ne ↦ ap (entry_at n i) (entry_drop_keep n q (some. qb) ne)]]

def prefix_drop (n : Nat) (q : Fin n) (v : FlagMap n) (i : Nat)
  (hi : Le i (fin_val n q))
  : Id (SignVec n) (prefix n (flag_drop n q v) i) (prefix n v i)
  ≔ funext (Fin n) (Option Bool) (prefix n (flag_drop n q v) i)
      (prefix n v i) (c ↦ entry_at_drop n q i hi (v c))

def entry_at_fresh (n : Nat) (r : Fin n) (b : Bool) (i : Nat)
  (hi : Le i (fin_val n r))
  : Id (Option Bool) (entry_at n i (some. (r, b))) none.
  ≔ ap (t ↦ bool_case (Option Bool) t (some. b) none.)
      (rank_lt_false n r i hi)

def prefix_append_at (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (unused : Id (Entry n) (v (a .fst)) none.) (i : Nat)
  (hi : Le i (fin_val n r)) (c : Fin n)
  : Id (Option Bool) (entry_at n i (flag_append n r a v c))
      (entry_at n i (v c))
  ≔ match fin_dec n (a .fst) c [
| inl. e ↦ calc
    entry_at n i (flag_append n r a v c)
    = entry_at n i (flag_append n r a v (a .fst))
        by ← ap (x ↦ entry_at n i (flag_append n r a v x)) e
    = entry_at n i (some. (r, a .snd))
        by ap (entry_at n i)
             (update_at (Entry n) n (a .fst) (some. (r, a .snd)) v)
    = none.
        by entry_at_fresh n r (a .snd) i hi
    = entry_at n i (v (a .fst))
        by ← ap (entry_at n i) unused
    = entry_at n i (v c)
        by ap (x ↦ entry_at n i (v x)) e ∎
| inr. ne ↦
    ap (entry_at n i)
      (update_away (Entry n) n (a .fst) c (some. (r, a .snd)) v ne)]

def prefix_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (unused : Id (Entry n) (v (a .fst)) none.) (i : Nat)
  (hi : Le i (fin_val n r))
  : Id (SignVec n) (prefix n (flag_append n r a v) i) (prefix n v i)
  ≔ funext (Fin n) (Option Bool) (prefix n (flag_append n r a v) i)
      (prefix n v i) (prefix_append_at n r a v unused i hi)

def entry_mono (n : Nat) (i i' : Nat) (h : Le i i') (o : Entry n)
  : Sum (Id (Option Bool) (entry_at n i o) none.)
      (Id (Option Bool) (entry_at n i o) (entry_at n i' o))
  ≔ match o [
| none. ↦ inl. none.
| some. qb ↦ match bool_cases (rank_lt n (qb .fst) i) [
  | inl. t ↦
      inr.
        (cat (Option Bool) (entry_at n i (some. qb)) (some. (qb .snd))
           (entry_at n i' (some. qb))
           (bool_case_true (Option Bool) (rank_lt n (qb .fst) i)
              (some. (qb .snd)) none. t)
           (inv (Option Bool) (entry_at n i' (some. qb)) (some. (qb .snd))
              (bool_case_true (Option Bool) (rank_lt n (qb .fst) i')
                 (some. (qb .snd)) none.
                 (le_b_true (suc. (fin_val n (qb .fst))) i'
                    (le_trans (suc. (fin_val n (qb .fst))) i i'
                       (le_from_le_b (suc. (fin_val n (qb .fst))) i t) h)))))
  | inr. f ↦
      inl.
        (bool_case_false (Option Bool) (rank_lt n (qb .fst) i)
           (some. (qb .snd)) none. f)]]

{` Extension at one coordinate, in two forms: agreeing wherever the first
is set, and being 0 or equal. `}
def agree_from_sum (o o' : Option Bool)
  (s : Sum (Id (Option Bool) o none.) (Id (Option Bool) o o')) (b : Bool)
  (e : Id (Option Bool) o (some. b))
  : Id (Option Bool) o' (some. b)
  ≔ match s [
| inl. z ↦
    absurd (Id (Option Bool) o' (some. b))
      (no_none_eq_some Bool b
         (cat (Option Bool) none. o (some. b) (inv (Option Bool) o none. z)
            e))
| inr. a ↦ cat (Option Bool) o' o (some. b) (inv (Option Bool) o o' a) e]

def sum_from_agree (o o' : Option Bool)
  (f : (b : Bool) → Id (Option Bool) o (some. b)
       → Id (Option Bool) o' (some. b))
  : Sum (Id (Option Bool) o none.) (Id (Option Bool) o o')
  ≔ match o [
| none. ↦ inl. (refl (none. : Option Bool))
| some. b ↦
    inr.
      (inv (Option Bool) o' (some. b) (f b (refl (some. b : Option Bool))))]

def prefix_mono (n : Nat) (v : FlagMap n) (i i' : Nat) (h : Le i i')
  : SvExtends n (prefix n v i) (prefix n v i')
  ≔ c ↦
    agree_from_sum (entry_at n i (v c)) (entry_at n i' (v c))
      (entry_mono n i i' h (v c))

def entry_from_has_rank (n : Nat) (o : Entry n) (q : Fin n)
  (h : HasRank n o q)
  : Id (Entry n) o (some. (q, entry_sign n o))
  ≔ match o [ none. ↦ match h [ ] | some. qb ↦ some. (h, refl (qb .snd)) ]

def has_rank_unique (n : Nat) (o : Entry n) (q q' : Fin n)
  (h : HasRank n o q) (h' : HasRank n o q')
  : Id (Fin n) q q'
  ≔ match o [
| none. ↦ match h [ ]
| some. qb ↦ cat (Fin n) q (qb .fst) q' (inv (Fin n) (qb .fst) q h) h']

def nonzero_prefix (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (i' : Fin n) (hk : Le 1 k) (i : Nat) (hi : Le 1 i)
  : Nonzero n (prefix n v i)
  ≔
  let q0 ≔ fin_zero n i' in
  let one : Id Nat 1 (suc. (fin_val n q0))
    ≔ suc. (inv Nat (fin_val n q0) zero. (fin_val_zero n i')) in
  let w ≔ ok .onto q0 (le_from_id 1 (suc. (fin_val n q0)) k one hk) in
  (w .fst,
   (entry_sign n (v (w .fst)),
    cat (Option Bool) (entry_at n i (v (w .fst)))
      (entry_at n i (some. (q0, entry_sign n (v (w .fst)))))
      (some. (entry_sign n (v (w .fst))))
      (ap (entry_at n i) (entry_from_has_rank n (v (w .fst)) q0 (w .snd)))
      (bool_case_true (Option Bool) (rank_lt n q0 i)
         (some. (entry_sign n (v (w .fst)))) none.
         (le_b_true (suc. (fin_val n q0)) i
            (le_from_id 1 (suc. (fin_val n q0)) i one hi)))))

{` Membership under the moves. `}
def in_entry_negate (n : Nat) (o : Entry n) (b : Bool)
  : Id Bool (in_entry n (entry_negate n o) b) (in_entry n o (bnot b))
  ≔ match o [ none. ↦ false. | some. qb ↦ beq_bnot_left (qb .snd) b ]

def in_flag_negate (n : Nat) (v : FlagMap n) (l : Label n)
  : Id Bool (in_flag n (flag_negate n v) l) (in_flag n v (label_neg n l))
  ≔ in_entry_negate n (v (l .fst)) (l .snd)

def in_entry_swap (n : Nat) (q : Fin n) (o : Entry n) (b : Bool)
  : Id Bool (in_entry n (entry_swap n q o) b) (in_entry n o b)
  ≔ match o [ none. ↦ false. | some. qb ↦ refl (beq (qb .snd) b) ]

def in_flag_swap (n : Nat) (q : Fin n) (v : FlagMap n) (l : Label n)
  : Id Bool (in_flag n (flag_swap n q v) l) (in_flag n v l)
  ≔ in_entry_swap n q (v (l .fst)) (l .snd)

def in_flag_drop (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (q c0 : Fin n) (h0 : HasRank n (v c0) q) (l : Label n)
  : Id Nat (bool_nat (in_flag n v l))
      (nat_add (bool_nat (in_flag n (flag_drop n q v) l))
         (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l)))
  ≔ match fin_dec n (l .fst) c0 [
| inl. e ↦ calc
    bool_nat (in_flag n v l)
    = bool_nat (in_entry n (v c0) (l .snd))
        by ap (c ↦ bool_nat (in_entry n (v c) (l .snd))) e
    = bool_nat (in_entry n (some. (q, entry_sign n (v c0))) (l .snd))
        by ap (o ↦ bool_nat (in_entry n o (l .snd)))
             (entry_from_has_rank n (v c0) q h0)
    = bool_nat (label_eqb n (c0, entry_sign n (v c0)) l)
        by ← ap bool_nat
               (label_eqb_same_fst n c0 (entry_sign n (v c0)) l e)
    = nat_add zero. (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l))
        by ← nat_add_zero_left
               (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l))
    = nat_add (bool_nat (in_flag n (flag_drop n q v) l))
        (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l))
        by ← ap
               (o ↦
                nat_add (bool_nat (in_entry n o (l .snd)))
                  (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l)))
               (cat (Entry n) (entry_drop n q (v (l .fst)))
                  (entry_drop n q (v c0)) none.
                  (ap (c ↦ entry_drop n q (v c)) e)
                  (entry_drop_has n q (v c0) h0)) ∎
| inr. ne ↦ calc
    bool_nat (in_flag n v l)
    = bool_nat (in_flag n (flag_drop n q v) l)
        by ← ap (o ↦ bool_nat (in_entry n o (l .snd)))
               (entry_drop_keep n q (v (l .fst))
                  (h ↦ ne (ok .inj (l .fst) c0 q h h0)))
    = nat_add (bool_nat (in_flag n (flag_drop n q v) l))
        (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l))
        by ← ap
               (b ↦
                nat_add (bool_nat (in_flag n (flag_drop n q v) l))
                  (bool_nat b))
               (label_eqb_diff_fst n (c0, entry_sign n (v c0)) l
                  (g ↦ ne (inv (Fin n) c0 (l .fst) g))) ∎]

def in_flag_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (unused : Id (Entry n) (v (a .fst)) none.) (l : Label n)
  : Id Nat (bool_nat (in_flag n (flag_append n r a v) l))
      (nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n a l)))
  ≔ match fin_dec n (a .fst) (l .fst) [
| inl. e ↦ calc
    bool_nat (in_flag n (flag_append n r a v) l)
    = bool_nat (in_entry n (flag_append n r a v (a .fst)) (l .snd))
        by ← ap
               (c ↦ bool_nat (in_entry n (flag_append n r a v c) (l .snd)))
               e
    = bool_nat (in_entry n (some. (r, a .snd)) (l .snd))
        by ap (o ↦ bool_nat (in_entry n o (l .snd)))
             (update_at (Entry n) n (a .fst) (some. (r, a .snd)) v)
    = bool_nat (label_eqb n a l)
        by ← ap bool_nat
               (label_eqb_same_fst n (a .fst) (a .snd) l
                  (inv (Fin n) (a .fst) (l .fst) e))
    = nat_add zero. (bool_nat (label_eqb n a l))
        by ← nat_add_zero_left (bool_nat (label_eqb n a l))
    = nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n a l))
        by ← ap
               (o ↦
                nat_add (bool_nat (in_entry n o (l .snd)))
                  (bool_nat (label_eqb n a l)))
               (cat (Entry n) (v (l .fst)) (v (a .fst)) none.
                  (ap v (inv (Fin n) (a .fst) (l .fst) e)) unused) ∎
| inr. ne ↦ calc
    bool_nat (in_flag n (flag_append n r a v) l)
    = bool_nat (in_flag n v l)
        by ap (o ↦ bool_nat (in_entry n o (l .snd)))
             (update_away (Entry n) n (a .fst) (l .fst) (some. (r, a .snd))
                v ne)
    = nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n a l))
        by ← ap (b ↦ nat_add (bool_nat (in_flag n v l)) (bool_nat b))
               (label_eqb_diff_fst n a l ne) ∎]

{` Ranks under the moves. `}
def below_negate (n : Nat) (k : Nat) (o : Entry n) (h : RankBelow n k o)
  : RankBelow n k (entry_negate n o)
  ≔ match o [ none. ↦ () | some. _ ↦ h ]

def has_rank_from_negate (n : Nat) (o : Entry n) (q : Fin n)
  (h : HasRank n (entry_negate n o) q)
  : HasRank n o q
  ≔ match o [ none. ↦ h | some. _ ↦ h ]

def has_rank_to_negate (n : Nat) (o : Entry n) (q : Fin n)
  (h : HasRank n o q)
  : HasRank n (entry_negate n o) q
  ≔ match o [ none. ↦ h | some. _ ↦ h ]

def ranks_negate (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  : RanksOK n k (flag_negate n v)
  ≔ (
  c ↦ below_negate n k (v c) (ok .below c),
  c c' q h h' ↦
    ok .inj c c' q (has_rank_from_negate n (v c) q h)
      (has_rank_from_negate n (v c') q h'),
  q lt ↦ (
    ok .onto q lt .fst,
    has_rank_to_negate n (v (ok .onto q lt .fst)) q (ok .onto q lt .snd)))

def lt_swap (n : Nat) (k : Nat) (q : Fin n)
  (hk : Le (suc. (suc. (fin_val n q))) k)
  (hn : Le (suc. (suc. (fin_val n q))) n) (r : Fin n)
  (lt : Le (suc. (fin_val n r)) k)
  : Le (suc. (fin_val n (transpose n q (fin_next n q) r))) k
  ≔ match fin_dec n r q [
| inl. e ↦
    le_from_id (suc. (suc. (fin_val n q)))
      (suc. (fin_val n (transpose n q (fin_next n q) r))) k
      (suc.
         (inv Nat (fin_val n (transpose n q (fin_next n q) r))
            (suc. (fin_val n q))
            (cat Nat (fin_val n (transpose n q (fin_next n q) r))
               (fin_val n (fin_next n q)) (suc. (fin_val n q))
               (ap (fin_val n)
                  (cat (Fin n) (transpose n q (fin_next n q) r)
                     (transpose n q (fin_next n q) q) (fin_next n q)
                     (ap (transpose n q (fin_next n q)) e)
                     (transpose_left n q (fin_next n q))))
               (fin_val_next n q hn)))) hk
| inr. nq ↦ match fin_dec n r (fin_next n q) [
  | inl. e ↦
      le_from_id (suc. (fin_val n q))
        (suc. (fin_val n (transpose n q (fin_next n q) r))) k
        (suc.
           (inv Nat (fin_val n (transpose n q (fin_next n q) r))
              (fin_val n q)
              (ap (fin_val n)
                 (cat (Fin n) (transpose n q (fin_next n q) r)
                    (transpose n q (fin_next n q) (fin_next n q)) q
                    (ap (transpose n q (fin_next n q)) e)
                    (transpose_right n q (fin_next n q) (next_ne n q hn))))))
        (le_trans (suc. (fin_val n q)) (suc. (suc. (fin_val n q))) k
           (le_suc (suc. (fin_val n q))) hk)
  | inr. nn ↦
      le_from_id (suc. (fin_val n r))
        (suc. (fin_val n (transpose n q (fin_next n q) r))) k
        (suc.
           (inv Nat (fin_val n (transpose n q (fin_next n q) r))
              (fin_val n r)
              (ap (fin_val n) (transpose_other n q (fin_next n q) r nq nn))))
        lt]]

def below_swap (n : Nat) (k : Nat) (q : Fin n)
  (hk : Le (suc. (suc. (fin_val n q))) k)
  (hn : Le (suc. (suc. (fin_val n q))) n) (o : Entry n)
  (h : RankBelow n k o)
  : RankBelow n k (entry_swap n q o)
  ≔ match o [ none. ↦ () | some. qb ↦ lt_swap n k q hk hn (qb .fst) h ]

def has_rank_from_swap (n : Nat) (q : Fin n)
  (hn : Le (suc. (suc. (fin_val n q))) n) (o : Entry n) (r : Fin n)
  (h : HasRank n (entry_swap n q o) r)
  : HasRank n o (transpose n q (fin_next n q) r)
  ≔ match o [
| none. ↦ h
| some. qb ↦
    cat (Fin n) (qb .fst)
      (transpose n q (fin_next n q)
         (transpose n q (fin_next n q) (qb .fst)))
      (transpose n q (fin_next n q) r)
      (inv (Fin n)
         (transpose n q (fin_next n q)
            (transpose n q (fin_next n q) (qb .fst))) (qb .fst)
         (transpose_invol n q (fin_next n q) (qb .fst) (next_ne n q hn)))
      (ap (transpose n q (fin_next n q)) h)]

def has_rank_to_swap (n : Nat) (q : Fin n)
  (hn : Le (suc. (suc. (fin_val n q))) n) (o : Entry n) (r : Fin n)
  (h : HasRank n o (transpose n q (fin_next n q) r))
  : HasRank n (entry_swap n q o) r
  ≔ match o [
| none. ↦ h
| some. qb ↦
    cat (Fin n) (transpose n q (fin_next n q) (qb .fst))
      (transpose n q (fin_next n q) (transpose n q (fin_next n q) r)) r
      (ap (transpose n q (fin_next n q)) h)
      (transpose_invol n q (fin_next n q) r (next_ne n q hn))]

def ranks_swap (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (q : Fin n) (hk : Le (suc. (suc. (fin_val n q))) k)
  (hn : Le (suc. (suc. (fin_val n q))) n)
  : RanksOK n k (flag_swap n q v)
  ≔ (
  c ↦ below_swap n k q hk hn (v c) (ok .below c),
  c c' r h h' ↦
    ok .inj c c' (transpose n q (fin_next n q) r)
      (has_rank_from_swap n q hn (v c) r h)
      (has_rank_from_swap n q hn (v c') r h'),
  r lt ↦
    let w
      ≔ ok .onto (transpose n q (fin_next n q) r)
          (lt_swap n k q hk hn r lt) in
    (w .fst, has_rank_to_swap n q hn (v (w .fst)) r (w .snd)))

def below_drop (n : Nat) (q : Fin n) (o : Entry n)
  (h : RankBelow n (suc. (fin_val n q)) o)
  : RankBelow n (fin_val n q) (entry_drop n q o)
  ≔ match o [
| none. ↦ ()
| some. qb ↦ match fin_dec n (qb .fst) q [
  | inl. e ↦
      tr (Entry n) (RankBelow n (fin_val n q)) none.
        (entry_drop n q (some. qb))
        (inv (Entry n) (entry_drop n q (some. qb)) none.
           (entry_drop_has n q (some. qb) e)) ()
  | inr. ne ↦
      tr (Entry n) (RankBelow n (fin_val n q)) (some. qb)
        (entry_drop n q (some. qb))
        (inv (Entry n) (entry_drop n q (some. qb)) (some. qb)
           (entry_drop_keep n q (some. qb) ne))
        (lt_from_le_ne (fin_val n (qb .fst)) (fin_val n q) h
           (val_ne_from_fin n (qb .fst) q ne))]]

def has_rank_from_drop (n : Nat) (q : Fin n) (o : Entry n) (r : Fin n)
  (h : HasRank n (entry_drop n q o) r)
  : HasRank n o r
  ≔ match o [
| none. ↦ h
| some. qb ↦ match fin_dec n (qb .fst) q [
  | inl. e ↦
    match
      tr (Entry n) (x ↦ HasRank n x r) (entry_drop n q (some. qb)) none.
        (entry_drop_has n q (some. qb) e) h [ ]
  | inr. ne ↦
      tr (Entry n) (x ↦ HasRank n x r) (entry_drop n q (some. qb))
        (some. qb) (entry_drop_keep n q (some. qb) ne) h]]

def has_rank_to_drop (n : Nat) (q : Fin n) (o : Entry n) (r : Fin n)
  (h : HasRank n o r) (ne : Not (Id (Fin n) r q))
  : HasRank n (entry_drop n q o) r
  ≔ match o [
| none. ↦ h
| some. qb ↦
    tr (Entry n) (x ↦ HasRank n x r) (some. qb) (entry_drop n q (some. qb))
      (inv (Entry n) (entry_drop n q (some. qb)) (some. qb)
         (entry_drop_keep n q (some. qb)
            (e ↦
             ne (cat (Fin n) r (qb .fst) q (inv (Fin n) (qb .fst) r h) e))))
      h]

def ranks_drop (n : Nat) (q : Fin n) (v : FlagMap n)
  (ok : RanksOK n (suc. (fin_val n q)) v)
  : RanksOK n (fin_val n q) (flag_drop n q v)
  ≔ (
  c ↦ below_drop n q (v c) (ok .below c),
  c c' r h h' ↦
    ok .inj c c' r (has_rank_from_drop n q (v c) r h)
      (has_rank_from_drop n q (v c') r h'),
  r lt ↦
    let w
      ≔ ok .onto r
          (le_trans (suc. (fin_val n r)) (fin_val n q) (suc. (fin_val n q))
             lt (le_suc (fin_val n q))) in
    (w .fst,
     has_rank_to_drop n q (v (w .fst)) r (w .snd)
       (e ↦
        no_suc_le_self (fin_val n q)
          (le_from_id (suc. (fin_val n r)) (suc. (fin_val n q))
             (fin_val n q) (suc. (ap (fin_val n) e)) lt))))

def below_weaken (n : Nat) (k : Nat) (o : Entry n) (h : RankBelow n k o)
  : RankBelow n (suc. k) o
  ≔ match o [
| none. ↦ ()
| some. qb ↦ le_trans (suc. (fin_val n (qb .fst))) k (suc. k) h (le_suc k)]

def rank_below_not_has (n : Nat) (r : Fin n) (o : Entry n)
  (hb : RankBelow n (fin_val n r) o) (h : HasRank n o r)
  : Empty
  ≔ match o [
| none. ↦ h
| some. qb ↦
    no_suc_le_self (fin_val n r)
      (le_from_id (suc. (fin_val n (qb .fst))) (suc. (fin_val n r))
         (fin_val n r) (suc. (ap (fin_val n) h)) hb)]

def append_at_new (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (c : Fin n) (e : Id (Fin n) (a .fst) c)
  : Id (Entry n) (flag_append n r a v c) (some. (r, a .snd))
  ≔ cat (Entry n) (flag_append n r a v c) (flag_append n r a v (a .fst))
      (some. (r, a .snd))
      (ap (flag_append n r a v) (inv (Fin n) (a .fst) c e))
      (update_at (Entry n) n (a .fst) (some. (r, a .snd)) v)

def append_at_old (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (c : Fin n) (ne : Not (Id (Fin n) (a .fst) c))
  : Id (Entry n) (flag_append n r a v c) (v c)
  ≔ update_away (Entry n) n (a .fst) c (some. (r, a .snd)) v ne

def has_rank_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (c q : Fin n) (h : HasRank n (flag_append n r a v c) q)
  : Sum (Prod (Id (Fin n) (a .fst) c) (Id (Fin n) r q))
      (Prod (Not (Id (Fin n) (a .fst) c)) (HasRank n (v c) q))
  ≔ match fin_dec n (a .fst) c [
| inl. e ↦
    inl.
      (e,
       tr (Entry n) (x ↦ HasRank n x q) (flag_append n r a v c)
         (some. (r, a .snd)) (append_at_new n r a v c e) h)
| inr. ne ↦
    inr.
      (ne,
       tr (Entry n) (x ↦ HasRank n x q) (flag_append n r a v c) (v c)
         (append_at_old n r a v c ne) h)]

def ranks_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (ok : RanksOK n (fin_val n r) v)
  (unused : Id (Entry n) (v (a .fst)) none.)
  : RanksOK n (suc. (fin_val n r)) (flag_append n r a v)
  ≔ (
  c ↦ match fin_dec n (a .fst) c [
  | inl. e ↦
      tr (Entry n) (RankBelow n (suc. (fin_val n r))) (some. (r, a .snd))
        (flag_append n r a v c)
        (inv (Entry n) (flag_append n r a v c) (some. (r, a .snd))
           (append_at_new n r a v c e)) (le_refl (suc. (fin_val n r)))
  | inr. ne ↦
      tr (Entry n) (RankBelow n (suc. (fin_val n r))) (v c)
        (flag_append n r a v c)
        (inv (Entry n) (flag_append n r a v c) (v c)
           (append_at_old n r a v c ne))
        (below_weaken n (fin_val n r) (v c) (ok .below c))],
  c c' q h h' ↦ match has_rank_append n r a v c q h [
  | inl. x ↦ match has_rank_append n r a v c' q h' [
    | inl. y ↦
        cat (Fin n) c (a .fst) c' (inv (Fin n) (a .fst) c (x .fst))
          (y .fst)
    | inr. y ↦
        absurd (Id (Fin n) c c')
          (rank_below_not_has n r (v c') (ok .below c')
             (tr (Fin n) (HasRank n (v c')) q r (inv (Fin n) r q (x .snd))
                (y .snd)))]
  | inr. x ↦ match has_rank_append n r a v c' q h' [
    | inl. y ↦
        absurd (Id (Fin n) c c')
          (rank_below_not_has n r (v c) (ok .below c)
             (tr (Fin n) (HasRank n (v c)) q r (inv (Fin n) r q (y .snd))
                (x .snd)))
    | inr. y ↦ ok .inj c c' q (x .snd) (y .snd)]],
  q lt ↦ match fin_dec n q r [
  | inl. e ↦ (
      a .fst,
      tr (Entry n) (x ↦ HasRank n x q) (some. (r, a .snd))
        (flag_append n r a v (a .fst))
        (inv (Entry n) (flag_append n r a v (a .fst)) (some. (r, a .snd))
           (append_at_new n r a v (a .fst) (refl (a .fst))))
        (inv (Fin n) q r e))
  | inr. ne ↦
      let w
        ≔ ok .onto q
            (lt_from_le_ne (fin_val n q) (fin_val n r) lt
               (val_ne_from_fin n q r ne)) in
      (w .fst,
       tr (Entry n) (x ↦ HasRank n x q) (v (w .fst))
         (flag_append n r a v (w .fst))
         (inv (Entry n) (flag_append n r a v (w .fst)) (v (w .fst))
            (append_at_old n r a v (w .fst)
               (e ↦
                tr (Entry n) (x ↦ HasRank n x q) (v (w .fst)) none.
                  (cat (Entry n) (v (w .fst)) (v (a .fst)) none.
                     (ap v (inv (Fin n) (a .fst) (w .fst) e)) unused)
                  (w .snd)))) (w .snd))])

{` A flag with an unused coordinate has room for another step. `}
def no_injection_missing (n : Nat) (f : Fin n → Fin n)
  (inj : Injective (Fin n) (Fin n) f) (a : Fin n)
  (miss : (q : Fin n) → Not (Id (Fin n) (f q) a))
  : Empty
  ≔ match n [
| zero. ↦ match a [ ]
| suc. m ↦
    pigeonhole m (q ↦ punch (Fin m) a (f q) (miss q))
      (q q' e ↦
       inj q q'
         (punch_injective (Fin m) a (f q) (f q') (miss q) (miss q') e))]

def rank_room (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (a : Fin n) (unused : Id (Entry n) (v a) none.)
  : Le (suc. k) n
  ≔ match le_dec (suc. k) n [
| inl. h ↦ h
| inr. nh ↦
    let hk : Le n k ≔ lt_from_not_le (suc. k) n nh in
    let w : (q : Fin n) → Pair (Fin n) (c ↦ HasRank n (v c) q)
      ≔ q ↦
        ok .onto q (le_trans (suc. (fin_val n q)) n k (fin_val_lt n q) hk)
      in
    absurd (Le (suc. k) n)
      (no_injection_missing n (q ↦ w q .fst)
         (q q' e ↦
          has_rank_unique n (v (w q .fst)) q q' (w q .snd)
            (tr (Fin n) (c ↦ HasRank n (v c) q') (w q' .fst) (w q .fst)
               (inv (Fin n) (w q .fst) (w q' .fst) e) (w q' .snd))) a
         (q e ↦
          tr (Entry n) (x ↦ HasRank n x q) (v a) none. unused
            (tr (Fin n) (c ↦ HasRank n (v c) q) (w q .fst) a e (w q .snd))))]

{` Labels and door conditions under the moves. `}
def lab_negate (n : Nat) (lam : SignVec n → Label n)
  (anti : Antipodal n n lam) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (i : Fin n) (hi : Le (suc. (fin_val n i)) k)
  : Id (Label n) (lab n lam (flag_negate n v) (some. i))
      (label_neg n (lab n lam v (some. i)))
  ≔ cat (Label n) (lam (prefix n (flag_negate n v) (suc. (fin_val n i))))
      (lam (sv_neg n (prefix n v (suc. (fin_val n i)))))
      (label_neg n (lam (prefix n v (suc. (fin_val n i)))))
      (ap lam (prefix_negate n v (suc. (fin_val n i))))
      (anti (prefix n v (suc. (fin_val n i)))
         (nonzero_prefix n k v ok i
            (le_trans 1 (suc. (fin_val n i)) k () hi) (suc. (fin_val n i))
            ()))

def tail_count (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (l : Label n)
  : Nat
  ≔ fin_sum n (i ↦ bool_nat (hit n lam k v l (some. i)))

def tail_from_door (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (h : DoorCond n lam k v (lab n lam v none.))
  (l : Label n)
  : Id Nat (tail_count n lam k v l) (bool_nat (in_flag n v l))
  ≔ nat_add_cancel_left (bool_nat (label_eqb n (lab n lam v none.) l))
      (tail_count n lam k v l) (bool_nat (in_flag n v l))
      (cat Nat
         (nat_add (bool_nat (label_eqb n (lab n lam v none.) l))
            (tail_count n lam k v l))
         (nat_add (bool_nat (in_flag n v l))
            (bool_nat (label_eqb n (lab n lam v none.) l)))
         (nat_add (bool_nat (label_eqb n (lab n lam v none.) l))
            (bool_nat (in_flag n v l))) (h l)
         (nat_add_comm (bool_nat (in_flag n v l))
            (bool_nat (label_eqb n (lab n lam v none.) l))))

def door_negate (n : Nat) (lam : SignVec n → Label n)
  (anti : Antipodal n n lam) (k : Fin (suc. n)) (v : FlagMap n)
  (ok : RanksOK n (fin_val (suc. n) k) v)
  (h : DoorCond n lam k v (lab n lam v none.))
  : DoorCond n lam k (flag_negate n v) (lab n lam (flag_negate n v) none.)
  ≔ l ↦ calc
  label_count n lam k (flag_negate n v) l
  = nat_add (bool_nat (label_eqb n (lab n lam (flag_negate n v) none.) l))
      (tail_count n lam k v (label_neg n l))
      by ap
           (nat_add
              (bool_nat (label_eqb n (lab n lam (flag_negate n v) none.) l)))
           (fin_sum_ext n
              (i ↦ bool_nat (hit n lam k (flag_negate n v) l (some. i)))
              (i ↦ bool_nat (hit n lam k v (label_neg n l) (some. i)))
              (i ↦
               ap bool_nat
                 (band_ext (at_pos n k (some. i)) (at_pos n k (some. i))
                    (label_eqb n (lab n lam (flag_negate n v) (some. i)) l)
                    (label_eqb n (lab n lam v (some. i)) (label_neg n l))
                    (refl (at_pos n k (some. i)))
                    (t ↦
                     cat Bool
                       (label_eqb n (lab n lam (flag_negate n v) (some. i))
                          l)
                       (label_eqb n (label_neg n (lab n lam v (some. i))) l)
                       (label_eqb n (lab n lam v (some. i)) (label_neg n l))
                       (ap (x ↦ label_eqb n x l)
                          (lab_negate n lam anti (fin_val (suc. n) k) v ok
                             i
                             (le_from_le_b (suc. (fin_val n i))
                                (fin_val (suc. n) k) t)))
                       (label_eqb_neg n (lab n lam v (some. i)) l)))))
  = nat_add (bool_nat (label_eqb n (lab n lam (flag_negate n v) none.) l))
      (bool_nat (in_flag n (flag_negate n v) l))
      by ap
           (nat_add
              (bool_nat (label_eqb n (lab n lam (flag_negate n v) none.) l)))
           (cat Nat (tail_count n lam k v (label_neg n l))
              (bool_nat (in_flag n v (label_neg n l)))
              (bool_nat (in_flag n (flag_negate n v) l))
              (tail_from_door n lam k v h (label_neg n l))
              (inv Nat (bool_nat (in_flag n (flag_negate n v) l))
                 (bool_nat (in_flag n v (label_neg n l)))
                 (ap bool_nat (in_flag_negate n v l))))
  = nat_add (bool_nat (in_flag n (flag_negate n v) l))
      (bool_nat (label_eqb n (lab n lam (flag_negate n v) none.) l))
      by nat_add_comm
           (bool_nat (label_eqb n (lab n lam (flag_negate n v) none.) l))
           (bool_nat (in_flag n (flag_negate n v) l)) ∎

def lab_swap (n : Nat) (lam : SignVec n → Label n) (q : Fin n)
  (v : FlagMap n) (hn : Le (suc. (suc. (fin_val n q))) n)
  (i : Fin (suc. n)) (ne : Not (Id (Fin (suc. n)) i (some. q)))
  : Id (Label n) (lab n lam (flag_swap n q v) i) (lab n lam v i)
  ≔ ap lam
      (prefix_swap n q v (fin_val (suc. n) i) hn
         (val_ne_from_fin (suc. n) i (some. q) ne))

def door_swap (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (q : Fin n) (hn : Le (suc. (suc. (fin_val n q))) n)
  (hj : Le (fin_val (suc. n) (some. q)) (fin_val (suc. n) k))
  (h : DoorCond n lam k v (lab n lam v (some. q)))
  : DoorCond n lam k (flag_swap n q v)
      (lab n lam (flag_swap n q v) (some. q))
  ≔ door_from_except n lam k (flag_swap n q v) (some. q) hj
      (l ↦
       calc
         count_except n lam k (flag_swap n q v) l (some. q)
         = count_except n lam k v l (some. q)
             by count_except_ext (suc. n) (hit n lam k (flag_swap n q v) l)
                  (hit n lam k v l) (some. q)
                  (i ne ↦
                   ap (x ↦ band (at_pos n k i) (label_eqb n x l))
                     (lab_swap n lam q v hn i ne))
         = bool_nat (in_flag n v l)
             by except_from_door n lam k v (some. q) hj h l
         = bool_nat (in_flag n (flag_swap n q v) l)
             by ← ap bool_nat (in_flag_swap n q v l) ∎)

def lab_drop (n : Nat) (lam : SignVec n → Label n) (q : Fin n)
  (v : FlagMap n) (i : Fin (suc. n))
  (hi : Le (fin_val (suc. n) i) (fin_val n q))
  : Id (Label n) (lab n lam (flag_drop n q v) i) (lab n lam v i)
  ≔ ap lam (prefix_drop n q v (fin_val (suc. n) i) hi)

def count_drop_at (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (q : Fin n) (ek : Id (Fin (suc. n)) (some. q) k)
  (l : Label n) (i : Fin (suc. n))
  : Id Bool (hit n lam (fin_inj n q) (flag_drop n q v) l i)
      (set_remove (suc. n) (some. q) (hit n lam k v l) i)
  ≔ match fin_dec (suc. n) i (some. q) [
| inl. e ↦
    cat Bool (hit n lam (fin_inj n q) (flag_drop n q v) l i) false.
      (set_remove (suc. n) (some. q) (hit n lam k v l) i)
      (ap (b ↦ band b (label_eqb n (lab n lam (flag_drop n q v) i) l))
         (cat Bool (at_pos n (fin_inj n q) i)
            (le_b (suc. (fin_val n q)) (fin_val n q)) false.
            (refl le_b (ap (fin_val (suc. n)) e) (fin_val_inj n q))
            (le_b_false (suc. (fin_val n q)) (fin_val n q)
               (no_suc_le_self (fin_val n q)))))
      (inv Bool (set_remove (suc. n) (some. q) (hit n lam k v l) i) false.
         (set_remove_at_self (suc. n) (some. q) i (hit n lam k v l) e
            (fin_dec (suc. n) i (some. q))))
| inr. ne ↦
    cat Bool (hit n lam (fin_inj n q) (flag_drop n q v) l i)
      (hit n lam k v l i)
      (set_remove (suc. n) (some. q) (hit n lam k v l) i)
      (band_ext (at_pos n (fin_inj n q) i) (at_pos n k i)
         (label_eqb n (lab n lam (flag_drop n q v) i) l)
         (label_eqb n (lab n lam v i) l)
         (calc
            at_pos n (fin_inj n q) i
            = le_b (fin_val (suc. n) i) (fin_val n q)
                by ap (le_b (fin_val (suc. n) i)) (fin_val_inj n q)
            = le_b (fin_val (suc. n) i) (suc. (fin_val n q))
                by ← le_b_suc (fin_val (suc. n) i) (fin_val n q)
                       (val_ne_from_fin (suc. n) i (some. q) ne)
            = at_pos n k i
                by ap (le_b (fin_val (suc. n) i))
                     (ap (fin_val (suc. n)) ek) ∎)
         (t ↦
          ap (x ↦ label_eqb n x l)
            (lab_drop n lam q v i
               (le_from_id_upper (fin_val (suc. n) i)
                  (fin_val (suc. n) (fin_inj n q)) (fin_val n q)
                  (fin_val_inj n q)
                  (le_from_le_b (fin_val (suc. n) i)
                     (fin_val (suc. n) (fin_inj n q)) t)))))
      (inv Bool (set_remove (suc. n) (some. q) (hit n lam k v l) i)
         (hit n lam k v l i)
         (set_remove_other (suc. n) (some. q) i (hit n lam k v l) ne))]

def count_drop (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (q : Fin n) (ek : Id (Fin (suc. n)) (some. q) k)
  (l : Label n)
  : Id Nat (label_count n lam (fin_inj n q) (flag_drop n q v) l)
      (count_except n lam k v l (some. q))
  ≔ fin_sum_ext (suc. n)
      (i ↦ bool_nat (hit n lam (fin_inj n q) (flag_drop n q v) l i))
      (i ↦ bool_nat (set_remove (suc. n) (some. q) (hit n lam k v l) i))
      (i ↦ ap bool_nat (count_drop_at n lam k v q ek l i))

def door_drop (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (ok : RanksOK n (fin_val (suc. n) k) v) (q : Fin n)
  (ek : Id (Fin (suc. n)) (some. q) k)
  (hj : Le (fin_val (suc. n) (some. q)) (fin_val (suc. n) k))
  (h : DoorCond n lam k v (lab n lam v (some. q))) (c0 : Fin n)
  (h0 : HasRank n (v c0) q)
  : DoorCond n lam (fin_inj n q) (flag_drop n q v)
      (c0, entry_sign n (v c0))
  ≔ l ↦ calc
  label_count n lam (fin_inj n q) (flag_drop n q v) l
  = count_except n lam k v l (some. q)
      by count_drop n lam k v q ek l
  = bool_nat (in_flag n v l)
      by except_from_door n lam k v (some. q) hj h l
  = nat_add (bool_nat (in_flag n (flag_drop n q v) l))
      (bool_nat (label_eqb n (c0, entry_sign n (v c0)) l))
      by in_flag_drop n (fin_val (suc. n) k) v ok q c0 h0 l ∎

def top_label_from_spec (n : Nat) (q : Fin n) (v : FlagMap n)
  (s : Sum (Pair (Fin n) (c ↦ HasRank n (v c) q))
         ((c : Fin n) → Not (HasRank n (v c) q)))
  (ex : Pair (Fin n) (c ↦ HasRank n (v c) q))
  : Pair (Fin n)
      (c ↦
       Prod (HasRank n (v c) q)
         (Id (Label n) (top_label_from n q v s) (c, entry_sign n (v c))))
  ≔ match s [
| inl. w ↦ (
    w .fst,
    (w .snd, refl ((w .fst, entry_sign n (v (w .fst))) : Label n)))
| inr. nothing ↦
    absurd
      (Pair (Fin n)
         (c ↦
          Prod (HasRank n (v c) q)
            (Id (Label n) (top_label_from n q v (inr. nothing))
               (c, entry_sign n (v c))))) (nothing (ex .fst) (ex .snd))]

def top_label_spec (n : Nat) (q : Fin n) (v : FlagMap n)
  (ex : Pair (Fin n) (c ↦ HasRank n (v c) q))
  : Pair (Fin n)
      (c ↦
       Prod (HasRank n (v c) q)
         (Id (Label n) (top_label n q v) (c, entry_sign n (v c))))
  ≔ top_label_from_spec n q v
      (fin_search n (c ↦ HasRank n (v c) q) (c ↦ has_rank_dec n (v c) q))
      ex

def lab_append (n : Nat) (lam : SignVec n → Label n) (r : Fin n)
  (a : Label n) (v : FlagMap n) (unused : Id (Entry n) (v (a .fst)) none.)
  (i : Fin (suc. n)) (hi : Le (fin_val (suc. n) i) (fin_val n r))
  : Id (Label n) (lab n lam (flag_append n r a v) i) (lab n lam v i)
  ≔ ap lam (prefix_append n r a v unused (fin_val (suc. n) i) hi)

def count_append_at (n : Nat) (lam : SignVec n → Label n)
  (k : Fin (suc. n)) (v : FlagMap n) (r : Fin n)
  (er : Id Nat (fin_val n r) (fin_val (suc. n) k)) (a : Label n)
  (unused : Id (Entry n) (v (a .fst)) none.) (l : Label n)
  (i : Fin (suc. n))
  : Id Bool
      (set_remove (suc. n) (some. r)
         (hit n lam (some. r) (flag_append n r a v) l) i)
      (hit n lam k v l i)
  ≔ match fin_dec (suc. n) i (some. r) [
| inl. e ↦
    cat Bool
      (set_remove (suc. n) (some. r)
         (hit n lam (some. r) (flag_append n r a v) l) i) false.
      (hit n lam k v l i)
      (set_remove_at_self (suc. n) (some. r) i
         (hit n lam (some. r) (flag_append n r a v) l) e
         (fin_dec (suc. n) i (some. r)))
      (inv Bool (hit n lam k v l i) false.
         (ap (b ↦ band b (label_eqb n (lab n lam v i) l))
            (cat Bool (at_pos n k i)
               (le_b (suc. (fin_val n r)) (fin_val n r)) false.
               (refl le_b (ap (fin_val (suc. n)) e)
                  (inv Nat (fin_val n r) (fin_val (suc. n) k) er))
               (le_b_false (suc. (fin_val n r)) (fin_val n r)
                  (no_suc_le_self (fin_val n r))))))
| inr. ne ↦
    cat Bool
      (set_remove (suc. n) (some. r)
         (hit n lam (some. r) (flag_append n r a v) l) i)
      (hit n lam (some. r) (flag_append n r a v) l i) (hit n lam k v l i)
      (set_remove_other (suc. n) (some. r) i
         (hit n lam (some. r) (flag_append n r a v) l) ne)
      (band_ext (at_pos n (some. r) i) (at_pos n k i)
         (label_eqb n (lab n lam (flag_append n r a v) i) l)
         (label_eqb n (lab n lam v i) l)
         (cat Bool (at_pos n (some. r) i)
            (le_b (fin_val (suc. n) i) (fin_val n r)) (at_pos n k i)
            (le_b_suc (fin_val (suc. n) i) (fin_val n r)
               (val_ne_from_fin (suc. n) i (some. r) ne))
            (ap (le_b (fin_val (suc. n) i)) er))
         (t ↦
          ap (x ↦ label_eqb n x l)
            (lab_append n lam r a v unused i
               (lt_from_le_ne (fin_val (suc. n) i) (suc. (fin_val n r))
                  (le_from_le_b (fin_val (suc. n) i) (suc. (fin_val n r)) t)
                  (val_ne_from_fin (suc. n) i (some. r) ne)))))]

def count_append (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (r : Fin n)
  (er : Id Nat (fin_val n r) (fin_val (suc. n) k)) (a : Label n)
  (unused : Id (Entry n) (v (a .fst)) none.) (l : Label n)
  : Id Nat (count_except n lam (some. r) (flag_append n r a v) l (some. r))
      (label_count n lam k v l)
  ≔ fin_sum_ext (suc. n)
      (i ↦
       bool_nat
         (set_remove (suc. n) (some. r)
            (hit n lam (some. r) (flag_append n r a v) l) i))
      (i ↦ bool_nat (hit n lam k v l i))
      (i ↦ ap bool_nat (count_append_at n lam k v r er a unused l i))

def door_append (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (r : Fin n)
  (er : Id Nat (fin_val n r) (fin_val (suc. n) k)) (a : Label n)
  (ad : AppDoorOK n lam k v a)
  : DoorCond n lam (some. r) (flag_append n r a v)
      (lab n lam (flag_append n r a v) (some. r))
  ≔ door_from_except n lam (some. r) (flag_append n r a v) (some. r)
      (le_refl (suc. (fin_val n r)))
      (l ↦
       calc
         count_except n lam (some. r) (flag_append n r a v) l (some. r)
         = label_count n lam k v l
             by count_append n lam k v r er a (ad .unused) l
         = nat_add (bool_nat (in_flag n v l)) (bool_nat (label_eqb n a l))
             by ad .cond l
         = bool_nat (in_flag n (flag_append n r a v) l)
             by ← in_flag_append n r a v (ad .unused) l ∎)

{` The moved codes are valid. `}
def negate_valid (n : Nat) (lam : SignVec n → Label n)
  (anti : Antipodal n n lam) (k : Fin (suc. n)) (v : FlagMap n)
  (ok : RanksOK n (fin_val (suc. n) k) v) (pd : PosDoorOK n lam k v none.)
  : Valid n lam (negate_code n k v)
  ≔ (
  ranks_negate n (fin_val (suc. n) k) v ok,
  ((), pd .started, door_negate n lam anti k v ok (pd .cond)))

def swap_bounds (n : Nat) (k : Fin (suc. n)) (q : Fin n)
  (ne : Not (Id (Fin (suc. n)) (some. q) k))
  (within : Le (fin_val (suc. n) (some. q)) (fin_val (suc. n) k))
  : Prod (Le (suc. (suc. (fin_val n q))) (fin_val (suc. n) k))
      (Le (suc. (suc. (fin_val n q))) n)
  ≔ (
  lt_from_le_ne (suc. (fin_val n q)) (fin_val (suc. n) k) within
    (val_ne_from_fin (suc. n) (some. q) k ne),
  le_trans (suc. (suc. (fin_val n q))) (fin_val (suc. n) k) n
    (lt_from_le_ne (suc. (fin_val n q)) (fin_val (suc. n) k) within
       (val_ne_from_fin (suc. n) (some. q) k ne)) (fin_val_le n k))

def swap_valid (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (ok : RanksOK n (fin_val (suc. n) k) v) (q : Fin n)
  (ne : Not (Id (Fin (suc. n)) (some. q) k))
  (pd : PosDoorOK n lam k v (some. q))
  : Valid n lam (swap_code n k q v)
  ≔
  let b ≔ swap_bounds n k q ne (pd .within) in
  (ranks_swap n (fin_val (suc. n) k) v ok q (b .fst) (b .snd),
   (pd .within,
    pd .started,
    door_swap n lam k v q (b .snd) (pd .within) (pd .cond)))

def ranks_at_top (n : Nat) (k : Fin (suc. n)) (v : FlagMap n)
  (ok : RanksOK n (fin_val (suc. n) k) v) (q : Fin n)
  (ek : Id (Fin (suc. n)) (some. q) k)
  : RanksOK n (suc. (fin_val n q)) v
  ≔ tr Nat (m ↦ RanksOK n m v) (fin_val (suc. n) k) (suc. (fin_val n q))
      (inv Nat (suc. (fin_val n q)) (fin_val (suc. n) k)
         (ap (fin_val (suc. n)) ek)) ok

def drop_valid (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (ok : RanksOK n (fin_val (suc. n) k) v) (q : Fin n)
  (ek : Id (Fin (suc. n)) (some. q) k) (pd : PosDoorOK n lam k v (some. q))
  : Valid n lam (drop_code n q v)
  ≔
  let ok' ≔ ranks_at_top n k v ok q ek in
  let spec
    ≔ top_label_spec n q v (ok' .onto q (le_refl (suc. (fin_val n q)))) in
  (tr Nat (m ↦ RanksOK n m (flag_drop n q v)) (fin_val n q)
     (fin_val (suc. n) (fin_inj n q))
     (inv Nat (fin_val (suc. n) (fin_inj n q)) (fin_val n q)
        (fin_val_inj n q)) (ranks_drop n q v ok'),
   (cat (Entry n) (flag_drop n q v (top_label n q v .fst))
      (flag_drop n q v (spec .fst)) none.
      (ap (x ↦ flag_drop n q v (x .fst)) (spec .snd .snd))
      (entry_drop_has n q (v (spec .fst)) (spec .snd .fst)),
    door_cond_rw n lam (fin_inj n q) (flag_drop n q v)
      (spec .fst, entry_sign n (v (spec .fst))) (top_label n q v)
      (inv (Label n) (top_label n q v)
         (spec .fst, entry_sign n (v (spec .fst))) (spec .snd .snd))
      (door_drop n lam k v ok q ek (pd .within) (pd .cond) (spec .fst)
         (spec .snd .fst))))

def append_valid (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (ok : RanksOK n (fin_val (suc. n) k) v) (a : Label n)
  (ad : AppDoorOK n lam k v a) (room : Le (suc. (fin_val (suc. n) k)) n)
  : Valid n lam (append_code n (fin_of_lt n (fin_val (suc. n) k) room) a v)
  ≔
  let r ≔ fin_of_lt n (fin_val (suc. n) k) room in
  let er : Id Nat (fin_val n r) (fin_val (suc. n) k)
    ≔ fin_val_of_lt n (fin_val (suc. n) k) room in
  (ranks_append n r a v
     (tr Nat (m ↦ RanksOK n m v) (fin_val (suc. n) k) (fin_val n r)
        (inv Nat (fin_val n r) (fin_val (suc. n) k) er) ok) (ad .unused),
   (le_refl (suc. (fin_val n r)),
    (e ↦ no_some_eq_none (Fin n) r e),
    door_append n lam k v r er a ad))

{` R on the codes of each door. `}
def r_drop (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (q : Fin n)
  (e : Id (Fin (suc. n)) (some. q) k)
  : Id (Code n) (r_door n k v (inl. (some. q))) (drop_code n q v)
  ≔ bool_case_true (Code n) (fin_eqb (suc. n) (some. q) k)
      (drop_code n q v) (swap_code n k q v)
      (fin_eqb_from_id (suc. n) (some. q) k e)

def r_swap (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (q : Fin n)
  (ne : Not (Id (Fin (suc. n)) (some. q) k))
  : Id (Code n) (r_door n k v (inl. (some. q))) (swap_code n k q v)
  ≔ bool_case_false (Code n) (fin_eqb (suc. n) (some. q) k)
      (drop_code n q v) (swap_code n k q v)
      (fin_eqb_from_ne (suc. n) (some. q) k ne)

def r_app_spec (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (a : Label n)
  (room : Le (suc. (fin_val (suc. n) k)) n)
  (d : Dec (Le (suc. (fin_val (suc. n) k)) n))
  : Id (Code n) (r_app_from n k v a d)
      (append_code n (fin_of_lt n (fin_val (suc. n) k) room) a v)
  ≔ match d [
| inl. h ↦
    ap (h' ↦ append_code n (fin_of_lt n (fin_val (suc. n) k) h') a v)
      (le_is_prop (suc. (fin_val (suc. n) k)) n h room)
| inr. nh ↦ match nh room [ ]]

def r_append (n : Nat) (k : Fin (suc. n)) (v : FlagMap n) (a : Label n)
  (room : Le (suc. (fin_val (suc. n) k)) n)
  : Id (Code n) (r_door n k v (inr. a))
      (append_code n (fin_of_lt n (fin_val (suc. n) k) room) a v)
  ≔ r_app_spec n k v a room (le_dec (suc. (fin_val (suc. n) k)) n)

def app_room (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (a : Label n) (val : Valid n lam (k, (v, inr. a)))
  : Le (suc. (fin_val (suc. n) k)) n
  ≔ rank_room n (fin_val (suc. n) k) v (val .fst) (a .fst)
      (val .snd .unused)

def r_door_valid (n : Nat) (lam : SignVec n → Label n)
  (anti : Antipodal n n lam) (k : Fin (suc. n)) (v : FlagMap n)
  (d : Door n) (val : Valid n lam (k, (v, d)))
  : Valid n lam (r_door n k v d)
  ≔ match d [
| inl. j ↦ match j [
  | none. ↦ negate_valid n lam anti k v (val .fst) (val .snd)
  | some. q ↦ match fin_dec (suc. n) (some. q) k [
    | inl. e ↦
        tr (Code n) (Valid n lam) (drop_code n q v)
          (r_door n k v (inl. (some. q)))
          (inv (Code n) (r_door n k v (inl. (some. q))) (drop_code n q v)
             (r_drop n k v q e))
          (drop_valid n lam k v (val .fst) q e (val .snd))
    | inr. ne ↦
        tr (Code n) (Valid n lam) (swap_code n k q v)
          (r_door n k v (inl. (some. q)))
          (inv (Code n) (r_door n k v (inl. (some. q))) (swap_code n k q v)
             (r_swap n k v q ne))
          (swap_valid n lam k v (val .fst) q ne (val .snd))]]
| inr. a ↦
    tr (Code n) (Valid n lam)
      (append_code n
         (fin_of_lt n (fin_val (suc. n) k) (app_room n lam k v a val)) a v)
      (r_door n k v (inr. a))
      (inv (Code n) (r_door n k v (inr. a))
         (append_code n
            (fin_of_lt n (fin_val (suc. n) k) (app_room n lam k v a val)) a
            v) (r_append n k v a (app_room n lam k v a val)))
      (append_valid n lam k v (val .fst) a (val .snd)
         (app_room n lam k v a val))]

{` Moving twice through the same door comes back. `}
def entry_negate_negate (n : Nat) (o : Entry n)
  : Id (Entry n) (entry_negate n (entry_negate n o)) o
  ≔ match o [
| none. ↦ none.
| some. qb ↦ some. (refl (qb .fst), bnot_bnot (qb .snd))]

def negate_negate (n : Nat) (v : FlagMap n)
  : Id (FlagMap n) (flag_negate n (flag_negate n v)) v
  ≔ funext (Fin n) (Entry n) (flag_negate n (flag_negate n v)) v
      (c ↦ entry_negate_negate n (v c))

def entry_swap_swap (n : Nat) (q : Fin n)
  (hn : Le (suc. (suc. (fin_val n q))) n) (o : Entry n)
  : Id (Entry n) (entry_swap n q (entry_swap n q o)) o
  ≔ match o [
| none. ↦ none.
| some. qb ↦
    some.
      (transpose_invol n q (fin_next n q) (qb .fst) (next_ne n q hn),
       refl (qb .snd))]

def swap_swap (n : Nat) (q : Fin n) (hn : Le (suc. (suc. (fin_val n q))) n)
  (v : FlagMap n)
  : Id (FlagMap n) (flag_swap n q (flag_swap n q v)) v
  ≔ funext (Fin n) (Entry n) (flag_swap n q (flag_swap n q v)) v
      (c ↦ entry_swap_swap n q hn (v c))

def append_drop_at (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (q c0 : Fin n) (h0 : HasRank n (v c0) q) (c : Fin n)
  : Id (Entry n)
      (flag_append n q (c0, entry_sign n (v c0)) (flag_drop n q v) c) (v c)
  ≔ match fin_dec n c0 c [
| inl. e ↦ calc
    flag_append n q (c0, entry_sign n (v c0)) (flag_drop n q v) c
    = some. (q, entry_sign n (v c0))
        by append_at_new n q (c0, entry_sign n (v c0)) (flag_drop n q v) c
             e
    = v c0
        by ← entry_from_has_rank n (v c0) q h0
    = v c
        by ap v e ∎
| inr. ne ↦ calc
    flag_append n q (c0, entry_sign n (v c0)) (flag_drop n q v) c
    = flag_drop n q v c
        by append_at_old n q (c0, entry_sign n (v c0)) (flag_drop n q v) c
             ne
    = v c
        by entry_drop_keep n q (v c) (h ↦ ne (ok .inj c0 c q h0 h)) ∎]

def append_drop (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (q c0 : Fin n) (h0 : HasRank n (v c0) q)
  : Id (FlagMap n)
      (flag_append n q (c0, entry_sign n (v c0)) (flag_drop n q v)) v
  ≔ funext (Fin n) (Entry n)
      (flag_append n q (c0, entry_sign n (v c0)) (flag_drop n q v)) v
      (append_drop_at n k v ok q c0 h0)

def drop_append_at (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (ok : RanksOK n (fin_val n r) v)
  (unused : Id (Entry n) (v (a .fst)) none.) (c : Fin n)
  : Id (Entry n) (entry_drop n r (flag_append n r a v c)) (v c)
  ≔ match fin_dec n (a .fst) c [
| inl. e ↦ calc
    entry_drop n r (flag_append n r a v c)
    = entry_drop n r (some. (r, a .snd))
        by ap (entry_drop n r) (append_at_new n r a v c e)
    = none.
        by entry_drop_has n r (some. (r, a .snd)) (refl r)
    = v (a .fst)
        by ← unused
    = v c
        by ap v e ∎
| inr. ne ↦ calc
    entry_drop n r (flag_append n r a v c)
    = entry_drop n r (v c)
        by ap (entry_drop n r) (append_at_old n r a v c ne)
    = v c
        by entry_drop_keep n r (v c)
             (h ↦ rank_below_not_has n r (v c) (ok .below c) h) ∎]

def drop_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (ok : RanksOK n (fin_val n r) v)
  (unused : Id (Entry n) (v (a .fst)) none.)
  : Id (FlagMap n) (flag_drop n r (flag_append n r a v)) v
  ≔ funext (Fin n) (Entry n) (flag_drop n r (flag_append n r a v)) v
      (drop_append_at n r a v ok unused)

def top_label_append (n : Nat) (r : Fin n) (a : Label n) (v : FlagMap n)
  (ok : RanksOK n (fin_val n r) v)
  (unused : Id (Entry n) (v (a .fst)) none.)
  : Id (Label n) (top_label n r (flag_append n r a v)) a
  ≔
  let spec
    ≔ top_label_spec n r (flag_append n r a v)
        (a .fst,
         tr (Entry n) (x ↦ HasRank n x r) (some. (r, a .snd))
           (flag_append n r a v (a .fst))
           (inv (Entry n) (flag_append n r a v (a .fst))
              (some. (r, a .snd))
              (append_at_new n r a v (a .fst) (refl (a .fst)))) (refl r))
    in
  match has_rank_append n r a v (spec .fst) r (spec .snd .fst) [
  | inl. x ↦
      cat (Label n) (top_label n r (flag_append n r a v))
        (spec .fst, entry_sign n (flag_append n r a v (spec .fst))) a
        (spec .snd .snd)
        (inv (Fin n) (a .fst) (spec .fst) (x .fst),
         ap (entry_sign n) (append_at_new n r a v (spec .fst) (x .fst)))
  | inr. x ↦
      absurd (Id (Label n) (top_label n r (flag_append n r a v)) a)
        (rank_below_not_has n r (v (spec .fst)) (ok .below (spec .fst))
           (x .snd))]

def r_door_invol (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n) (val : Valid n lam (k, (v, d)))
  : Id (Code n) (r_move n (r_door n k v d)) (k, (v, d))
  ≔ match d [
| inl. j ↦ match j [
  | none. ↦ (refl k, (negate_negate n v, refl (inl. none. : Door n)))
  | some. q ↦ match fin_dec (suc. n) (some. q) k [
    | inl. e ↦
        let ok' ≔ ranks_at_top n k v (val .fst) q e in
        let spec
          ≔ top_label_spec n q v
              (ok' .onto q (le_refl (suc. (fin_val n q)))) in
        let room' : Le (suc. (fin_val (suc. n) (fin_inj n q))) n
          ≔ le_from_id (suc. (fin_val n q))
              (suc. (fin_val (suc. n) (fin_inj n q))) n
              (suc.
                 (inv Nat (fin_val (suc. n) (fin_inj n q)) (fin_val n q)
                    (fin_val_inj n q))) (fin_val_lt n q) in
        let r' ≔ fin_of_lt n (fin_val (suc. n) (fin_inj n q)) room' in
        let er' : Id (Fin n) r' q
          ≔ fin_val_injective n r' q
              (cat Nat (fin_val n r') (fin_val (suc. n) (fin_inj n q))
                 (fin_val n q)
                 (fin_val_of_lt n (fin_val (suc. n) (fin_inj n q)) room')
                 (fin_val_inj n q)) in
        calc
          r_move n (r_door n k v (inl. (some. q)))
          = r_move n (drop_code n q v)
              by ap (r_move n) (r_drop n k v q e)
          = append_code n r' (top_label n q v) (flag_drop n q v)
              by r_append n (fin_inj n q) (flag_drop n q v)
                   (top_label n q v) room'
          = append_code n q (top_label n q v) (flag_drop n q v)
              by ap
                   (x ↦ append_code n x (top_label n q v) (flag_drop n q v))
                   er'
          = append_code n q (spec .fst, entry_sign n (v (spec .fst)))
              (flag_drop n q v)
              by ap (x ↦ append_code n q x (flag_drop n q v))
                   (spec .snd .snd)
          = (k, (v, inl. (some. q)))
              by (e,
                  (append_drop n (fin_val (suc. n) k) v (val .fst) q
                     (spec .fst) (spec .snd .fst),
                   refl (inl. (some. q) : Door n))) ∎
    | inr. ne ↦
        let b ≔ swap_bounds n k q ne (val .snd .within) in
        calc
          r_move n (r_door n k v (inl. (some. q)))
          = r_move n (swap_code n k q v)
              by ap (r_move n) (r_swap n k v q ne)
          = swap_code n k q (flag_swap n q v)
              by r_swap n k (flag_swap n q v) q ne
          = (k, (v, inl. (some. q)))
              by (refl k,
                  (swap_swap n q (b .snd) v,
                   refl (inl. (some. q) : Door n))) ∎]]
| inr. a ↦
    let room ≔ app_room n lam k v a val in
    let r ≔ fin_of_lt n (fin_val (suc. n) k) room in
    let er : Id Nat (fin_val n r) (fin_val (suc. n) k)
      ≔ fin_val_of_lt n (fin_val (suc. n) k) room in
    let ok' : RanksOK n (fin_val n r) v
      ≔ tr Nat (m ↦ RanksOK n m v) (fin_val (suc. n) k) (fin_val n r)
          (inv Nat (fin_val n r) (fin_val (suc. n) k) er) (val .fst) in
    calc
      r_move n (r_door n k v (inr. a))
      = r_move n (append_code n r a v)
          by ap (r_move n) (r_append n k v a room)
      = drop_code n r (flag_append n r a v)
          by r_drop n (some. r) (flag_append n r a v) r
               (refl (some. r : Fin (suc. n)))
      = (k, (v, inr. a))
          by (fin_val_injective (suc. n) (fin_inj n r) k
                (cat Nat (fin_val (suc. n) (fin_inj n r)) (fin_val n r)
                   (fin_val (suc. n) k) (fin_val_inj n r) er),
              (drop_append n r a v ok' (val .snd .unused),
               inr. (top_label_append n r a v ok' (val .snd .unused)))) ∎]

{` R fixes no valid code. `}
def entry_negate_ne (n : Nat) (o : Entry n) (q : Fin n) (h : HasRank n o q)
  : Not (Id (Entry n) (entry_negate n o) o)
  ≔ match o [
| none. ↦ match h [ ]
| some. qb ↦ e ↦
    no_bnot_eq_self (qb .snd)
      (some_injective (Prod (Fin n) Bool) (qb .fst, bnot (qb .snd)) qb e
         .snd)]

def negate_ne (n : Nat) (k : Fin (suc. n)) (v : FlagMap n)
  (ok : RanksOK n (fin_val (suc. n) k) v)
  (started : Not (Id (Fin (suc. n)) k none.))
  : Not (Id (FlagMap n) (flag_negate n v) v)
  ≔ match k [
| none. ↦ match started none. [ ]
| some. k0 ↦ E ↦
    let q0 ≔ fin_zero n k0 in
    let w
      ≔ ok .onto q0
          (le_from_id 1 (suc. (fin_val n q0)) (suc. (fin_val n k0))
             (suc. (inv Nat (fin_val n q0) zero. (fin_val_zero n k0))) ())
      in
    entry_negate_ne n (v (w .fst)) q0 (w .snd)
      (happly (Fin n) (Entry n) (flag_negate n v) v E (w .fst))]

def entry_swap_ne (n : Nat) (q : Fin n)
  (hn : Le (suc. (suc. (fin_val n q))) n) (o : Entry n) (h : HasRank n o q)
  : Not (Id (Entry n) (entry_swap n q o) o)
  ≔ match o [
| none. ↦ match h [ ]
| some. qb ↦ e ↦
    next_ne n q hn
      (calc
         fin_next n q
         = transpose n q (fin_next n q) q
             by ← transpose_left n q (fin_next n q)
         = transpose n q (fin_next n q) (qb .fst)
             by ← ap (transpose n q (fin_next n q)) h
         = qb .fst
             by some_injective (Prod (Fin n) Bool)
                  (transpose n q (fin_next n q) (qb .fst), qb .snd) qb e
                  .fst
         = q
             by h ∎)]

def swap_ne (n : Nat) (k : Nat) (v : FlagMap n) (ok : RanksOK n k v)
  (q : Fin n) (hk : Le (suc. (fin_val n q)) k)
  (hn : Le (suc. (suc. (fin_val n q))) n)
  : Not (Id (FlagMap n) (flag_swap n q v) v)
  ≔ E ↦
    entry_swap_ne n q hn (v (ok .onto q hk .fst)) (ok .onto q hk .snd)
      (happly (Fin n) (Entry n) (flag_swap n q v) v E (ok .onto q hk .fst))

def r_door_ne (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n) (val : Valid n lam (k, (v, d)))
  : Not (Id (Code n) (r_door n k v d) (k, (v, d)))
  ≔ match d [
| inl. j ↦ match j [
  | none. ↦ E ↦
      negate_ne n k v (val .fst) (val .snd .started) (E .snd .fst)
  | some. q ↦ match fin_dec (suc. n) (some. q) k [
    | inl. e ↦ E ↦
        no_inl_eq_inr (Fin (suc. n)) (Label n) (some. q) (top_label n q v)
          (inv (Door n) (inr. (top_label n q v)) (inl. (some. q))
             (cat (Code n) (drop_code n q v)
                  (r_door n k v (inl. (some. q))) (k, (v, inl. (some. q)))
                  (inv (Code n) (r_door n k v (inl. (some. q)))
                     (drop_code n q v) (r_drop n k v q e)) E
              .snd
              .snd))
    | inr. ne ↦ E ↦
        swap_ne n (fin_val (suc. n) k) v (val .fst) q (val .snd .within)
          (swap_bounds n k q ne (val .snd .within) .snd)
          (cat (Code n) (swap_code n k q v) (r_door n k v (inl. (some. q)))
               (k, (v, inl. (some. q)))
               (inv (Code n) (r_door n k v (inl. (some. q)))
                  (swap_code n k q v) (r_swap n k v q ne)) E
           .snd
           .fst)]]
| inr. a ↦ E ↦
    no_inl_eq_inr (Fin (suc. n)) (Label n)
      (some. (fin_of_lt n (fin_val (suc. n) k) (app_room n lam k v a val)))
      a
      (cat (Code n)
           (append_code n
              (fin_of_lt n (fin_val (suc. n) k) (app_room n lam k v a val))
              a v) (r_door n k v (inr. a)) (k, (v, inr. a))
           (inv (Code n) (r_door n k v (inr. a))
              (append_code n
                 (fin_of_lt n (fin_val (suc. n) k)
                    (app_room n lam k v a val)) a v)
              (r_append n k v a (app_room n lam k v a val))) E
       .snd
       .snd)]

{` R is an involution with no fixed points among the valid codes. `}
def r_valid_eq (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (h : Valid n lam c)
  : Id (Code n) (tucker_r n lam c) (r_move n c)
  ≔ bool_case_true (Code n) (valid_b n lam c) (r_move n c) c
      (decide_yes (Valid n lam c) (valid_dec n lam c) h)

def r_invalid_eq (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (h : Not (Valid n lam c))
  : Id (Code n) (tucker_r n lam c) c
  ≔ bool_case_false (Code n) (valid_b n lam c) (r_move n c) c
      (decide_no (Valid n lam c) (valid_dec n lam c) h)

def r_invol (n : Nat) (lam : SignVec n → Label n)
  (anti : Antipodal n n lam) (c : Code n)
  : Id (Code n) (tucker_r n lam (tucker_r n lam c)) c
  ≔ match valid_dec n lam c [
| inl. h ↦ calc
    tucker_r n lam (tucker_r n lam c)
    = tucker_r n lam (r_move n c)
        by ap (tucker_r n lam) (r_valid_eq n lam c h)
    = r_move n (r_move n c)
        by r_valid_eq n lam (r_move n c)
             (r_door_valid n lam anti (c .fst) (c .snd .fst) (c .snd .snd)
                h)
    = c
        by r_door_invol n lam (c .fst) (c .snd .fst) (c .snd .snd) h ∎
| inr. nh ↦
    cat (Code n) (tucker_r n lam (tucker_r n lam c)) (tucker_r n lam c) c
      (ap (tucker_r n lam) (r_invalid_eq n lam c nh))
      (r_invalid_eq n lam c nh)]

def r_moves_valid (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (h : Valid n lam c)
  : Not (Id (Code n) (tucker_r n lam c) c)
  ≔ e ↦
    r_door_ne n lam (c .fst) (c .snd .fst) (c .snd .snd) h
      (cat (Code n) (r_move n c) (tucker_r n lam c) c
         (inv (Code n) (tucker_r n lam c) (r_move n c)
            (r_valid_eq n lam c h)) e)

{` Searching a predicate whose count is known. `}
def found_from_count (m : Nat) (f : Fin m → Bool)
  (h : Id Nat (fin_count m f) 1) (s : Search m f)
  : Pair (Fin m) (i ↦ Id Bool (f i) true.)
  ≔ match s [
| inl. w ↦ w
| inr. nothing ↦
    absurd (Pair (Fin m) (i ↦ Id Bool (f i) true.))
      (le_from_id_upper 1 1 zero.
         (cat Nat 1 (fin_count m f) zero. (inv Nat (fin_count m f) 1 h)
            (count_zero_from_none m f nothing)) ())]

def none_from_count (m : Nat) (f : Fin m → Bool)
  (h : Id Nat (fin_count m f) zero.) (i : Fin m)
  : Not (Id Bool (f i) true.)
  ≔ fi ↦ le_from_id_upper 1 (fin_count m f) zero. h (count_pos m f i fi)

def count_one_unique (m : Nat) (f : Fin m → Bool)
  (h : Id Nat (fin_count m f) 1) (x y : Fin m) (fx : Id Bool (f x) true.)
  (fy : Id Bool (f y) true.)
  : Id (Fin m) x y
  ≔ count_unique m f
      (le_from_id 1 (fin_count m f) 1 (inv Nat (fin_count m f) 1 h) ()) x y
      fx fy

{` T on the codes of each door, whatever the searches return. `}
def t_pos_found (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j p : Fin (suc. n))
  (hp : Id Bool (other_pos n lam k v j p) true.)
  (h1 : Id Nat (fin_count (suc. n) (other_pos n lam k v j)) 1)
  (s : Search (suc. n) (other_pos n lam k v j))
  : Id (Code n) (t_pos_from n lam k v j s) (k, (v, inl. p))
  ≔ match s [
| inl. w ↦ (
    refl k,
    (refl v,
     inl.
       (count_one_unique (suc. n) (other_pos n lam k v j) h1 (w .fst) p
          (w .snd) hp)))
| inr. nothing ↦ match nothing p hp [ ]]

def t_pos_empty (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n))
  (h0 : Id Nat (fin_count (suc. n) (other_pos n lam k v j)) zero.)
  (s : Search (suc. n) (other_pos n lam k v j))
  : Id (Code n) (t_pos_from n lam k v j s)
      (bool_case (Code n) (entry_used n (v (lab n lam v j .fst)))
         (k, (v, inl. j)) (k, (v, inr. (lab n lam v j))))
  ≔ match s [
| inl. w ↦
  match
    none_from_count (suc. n) (other_pos n lam k v j) h0 (w .fst) (w .snd) [ ]
| inr. _ ↦
    refl
      (bool_case (Code n) (entry_used n (v (lab n lam v j .fst)))
         (k, (v, inl. j)) (k, (v, inr. (lab n lam v j))))]

def t_app_found (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (a : Label n) (p : Fin (suc. n))
  (hp : Id Bool (hit n lam k v a p) true.)
  (h1 : Id Nat (label_count n lam k v a) 1)
  (s : Search (suc. n) (hit n lam k v a))
  : Id (Code n) (t_app_from n lam k v a s) (k, (v, inl. p))
  ≔ match s [
| inl. w ↦ (
    refl k,
    (refl v,
     inl.
       (count_one_unique (suc. n) (hit n lam k v a) h1 (w .fst) p (w .snd)
          hp)))
| inr. nothing ↦ match nothing p hp [ ]]

def in_entry_flip (n : Nat) (o : Entry n) (b : Bool)
  (used : Id Bool (entry_used n o) true.)
  (out : Id Bool (in_entry n o b) false.)
  : Id Bool (in_entry n o (bnot b)) true.
  ≔ match o [
| none. ↦ match no_false_eq_true used [ ]
| some. qb ↦ beq_flip (qb .snd) b out]

def entry_none (n : Nat) (o : Entry n)
  (h : Id Bool (entry_used n o) false.)
  : Id (Entry n) o none.
  ≔ match o [
| none. ↦ refl (none. : Entry n)
| some. _ ↦ match no_true_eq_false h [ ]]

def entry_none_below (n : Nat) (o : Entry n) (h : RankBelow n zero. o)
  : Id (Entry n) o none.
  ≔ match o [ none. ↦ refl (none. : Entry n) | some. _ ↦ match h [ ] ]

def fin_none_from_le (n : Nat) (p : Fin (suc. n))
  (h : Le (fin_val (suc. n) p) zero.)
  : Id (Fin (suc. n)) p none.
  ≔ match p [ none. ↦ refl (none. : Fin (suc. n)) | some. _ ↦ match h [ ] ]

{` What T does to a valid code: either it fixes the code, which is then
the start or carries a complementary pair, or it moves the code to a
valid one that it moves back. `}
def TStep (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n)
  : Type
  ≔ Sum
      (Prod (Id (Code n) (t_door n lam k v d) (k, (v, d)))
         (Sum (Id (Code n) (k, (v, d)) (start_code n lam))
            (Complementary n n lam)))
      (Prod (Valid n lam (t_door n lam k v d))
         (Prod
            (Id (Code n) (t_move n lam (t_door n lam k v d)) (k, (v, d)))
            (Not (Id (Code n) (t_door n lam k v d) (k, (v, d))))))

def t_step_pair (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n)) (val : Valid n lam (k, (v, inl. j)))
  (hin : Id Bool (in_flag n v (lab n lam v j)) true.)
  : TStep n lam k v (inl. j)
  ≔
  let e : Label n ≔ lab n lam v j in
  let cnt : Id Nat (fin_count (suc. n) (other_pos n lam k v j)) 1
    ≔ cat Nat (count_except n lam k v e j) (bool_nat (in_flag n v e)) 1
        (except_from_door n lam k v j (val .snd .within) (val .snd .cond) e)
        (ap bool_nat hin) in
  let w
    ≔ found_from_count (suc. n) (other_pos n lam k v j) cnt
        (search (suc. n) (other_pos n lam k v j)) in
  let p : Fin (suc. n) ≔ w .fst in
  let sr ≔ set_remove_true (suc. n) j (hit n lam k v e) p (w .snd) in
  let lab_p : Id (Label n) (lab n lam v p) e
    ≔ lab_from_hit n lam k v e p (sr .snd) in
  let within_p ≔ within_from_hit n lam k v e p (sr .snd) in
  let cond_p : DoorCond n lam k v (lab n lam v p)
    ≔ door_cond_rw n lam k v e (lab n lam v p)
        (inv (Label n) (lab n lam v p) e lab_p) (val .snd .cond) in
  let tc : Id (Code n) (t_door n lam k v (inl. j)) (k, (v, inl. p))
    ≔ t_pos_found n lam k v j p (w .snd) cnt
        (search (suc. n) (other_pos n lam k v j)) in
  let cnt_p : Id Nat (fin_count (suc. n) (other_pos n lam k v p)) 1
    ≔ cat Nat (count_except n lam k v (lab n lam v p) p)
        (bool_nat (in_flag n v (lab n lam v p))) 1
        (except_from_door n lam k v p within_p cond_p (lab n lam v p))
        (ap bool_nat
           (cat Bool (in_flag n v (lab n lam v p)) (in_flag n v e) true.
              (ap (in_flag n v) lab_p) hin)) in
  let hj : Id Bool (other_pos n lam k v p j) true. ≔ calc
    other_pos n lam k v p j
    = hit n lam k v (lab n lam v p) j
        by set_remove_other (suc. n) p j (hit n lam k v (lab n lam v p))
             (x ↦ sr .fst (inv (Fin (suc. n)) j p x))
    = hit n lam k v e j
        by ap (l ↦ hit n lam k v l j) lab_p
    = true.
        by hit_from n lam k v e j (val .snd .within) (refl e) ∎ in
  inr.
    (tr (Code n) (Valid n lam) (k, (v, inl. p)) (t_door n lam k v (inl. j))
       (inv (Code n) (t_door n lam k v (inl. j)) (k, (v, inl. p)) tc)
       (val .fst, (within_p, val .snd .started, cond_p)),
     (cat (Code n) (t_move n lam (t_door n lam k v (inl. j)))
        (t_door n lam k v (inl. p)) (k, (v, inl. j)) (ap (t_move n lam) tc)
        (t_pos_found n lam k v p j hj cnt_p
           (search (suc. n) (other_pos n lam k v p))),
      E ↦
        sr .fst
          (inl_injective (Fin (suc. n)) (Label n) p j
             (cat (Code n) (k, (v, inl. p)) (t_door n lam k v (inl. j))
                  (k, (v, inl. j))
                  (inv (Code n) (t_door n lam k v (inl. j))
                     (k, (v, inl. p)) tc) E
              .snd
              .snd))))

def pos_complementary (n : Nat) (lam : SignVec n → Label n)
  (k : Fin (suc. n)) (v : FlagMap n) (j : Fin (suc. n))
  (val : Valid n lam (k, (v, inl. j)))
  (hout : Id Bool (in_flag n v (lab n lam v j)) false.)
  (used : Id Bool (entry_used n (v (lab n lam v j .fst))) true.)
  : Complementary n n lam
  ≔
  let e : Label n ≔ lab n lam v j in
  let cnt : Id Nat (label_count n lam k v (label_neg n e)) 1
    ≔ cat Nat (label_count n lam k v (label_neg n e))
        (nat_add (bool_nat (in_flag n v (label_neg n e)))
           (bool_nat (label_eqb n e (label_neg n e)))) 1
        (val .snd .cond (label_neg n e))
        (refl (b c ↦ nat_add (bool_nat b) (bool_nat c))
           (in_entry_flip n (v (e .fst)) (e .snd) used hout)
           (label_eqb_false n e (label_neg n e) (label_neg_ne n e))) in
  let w
    ≔ found_from_count (suc. n) (hit n lam k v (label_neg n e)) cnt
        (search (suc. n) (hit n lam k v (label_neg n e))) in
  let p : Fin (suc. n) ≔ w .fst in
  let lab_p : Id (Label n) (lab n lam v p) (label_neg n e)
    ≔ lab_from_hit n lam k v (label_neg n e) p (w .snd) in
  match le_dec (fin_val (suc. n) j) (fin_val (suc. n) p) [
  | inl. h ↦ (
      prefix n v (fin_val (suc. n) j),
      prefix n v (fin_val (suc. n) p),
      prefix_mono n v (fin_val (suc. n) j) (fin_val (suc. n) p) h,
      lab_p)
  | inr. nh ↦ (
      prefix n v (fin_val (suc. n) p),
      prefix n v (fin_val (suc. n) j),
      prefix_mono n v (fin_val (suc. n) p) (fin_val (suc. n) j)
        (le_trans (fin_val (suc. n) p) (suc. (fin_val (suc. n) p))
           (fin_val (suc. n) j) (le_suc (fin_val (suc. n) p))
           (lt_from_not_le (fin_val (suc. n) j) (fin_val (suc. n) p) nh)),
      cat (Label n) e (label_neg n (label_neg n e))
        (label_neg n (lab n lam v p))
        (inv (Label n) (label_neg n (label_neg n e)) e (label_neg_neg n e))
        (ap (label_neg n)
           (inv (Label n) (lab n lam v p) (label_neg n e) lab_p)))]

def t_pos_none (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n)) (val : Valid n lam (k, (v, inl. j)))
  (hout : Id Bool (in_flag n v (lab n lam v j)) false.)
  : Id (Code n) (t_door n lam k v (inl. j))
      (bool_case (Code n) (entry_used n (v (lab n lam v j .fst)))
         (k, (v, inl. j)) (k, (v, inr. (lab n lam v j))))
  ≔ t_pos_empty n lam k v j
      (cat Nat (count_except n lam k v (lab n lam v j) j)
         (bool_nat (in_flag n v (lab n lam v j))) zero.
         (except_from_door n lam k v j (val .snd .within) (val .snd .cond)
            (lab n lam v j)) (ap bool_nat hout))
      (search (suc. n) (other_pos n lam k v j))

def t_step_comp (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n)) (val : Valid n lam (k, (v, inl. j)))
  (hout : Id Bool (in_flag n v (lab n lam v j)) false.)
  (used : Id Bool (entry_used n (v (lab n lam v j .fst))) true.)
  : TStep n lam k v (inl. j)
  ≔ inl.
      (cat (Code n) (t_door n lam k v (inl. j))
         (bool_case (Code n) (entry_used n (v (lab n lam v j .fst)))
            (k, (v, inl. j)) (k, (v, inr. (lab n lam v j))))
         (k, (v, inl. j)) (t_pos_none n lam k v j val hout)
         (bool_case_true (Code n) (entry_used n (v (lab n lam v j .fst)))
            (k, (v, inl. j)) (k, (v, inr. (lab n lam v j))) used),
       inr. (pos_complementary n lam k v j val hout used))

def t_step_leave (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n)) (val : Valid n lam (k, (v, inl. j)))
  (hout : Id Bool (in_flag n v (lab n lam v j)) false.)
  (free : Id Bool (entry_used n (v (lab n lam v j .fst))) false.)
  : TStep n lam k v (inl. j)
  ≔
  let e : Label n ≔ lab n lam v j in
  let tc : Id (Code n) (t_door n lam k v (inl. j)) (k, (v, inr. e))
    ≔ cat (Code n) (t_door n lam k v (inl. j))
        (bool_case (Code n) (entry_used n (v (e .fst))) (k, (v, inl. j))
           (k, (v, inr. e))) (k, (v, inr. e))
        (t_pos_none n lam k v j val hout)
        (bool_case_false (Code n) (entry_used n (v (e .fst)))
           (k, (v, inl. j)) (k, (v, inr. e)) free) in
  let back : Id (Code n) (t_door n lam k v (inr. e)) (k, (v, inl. j))
    ≔ cat (Code n) (t_door n lam k v (inr. e))
        (t_app_from n lam k v e (search (suc. n) (hit n lam k v e)))
        (k, (v, inl. j))
        (bool_case_false (Code n) (fin_eqb (suc. n) k none.)
           (k, (v, inr. e))
           (t_app_from n lam k v e (search (suc. n) (hit n lam k v e)))
           (fin_eqb_from_ne (suc. n) k none. (val .snd .started)))
        (t_app_found n lam k v e j
           (hit_from n lam k v e j (val .snd .within) (refl e))
           (count_self n lam k v e (val .snd .cond) hout)
           (search (suc. n) (hit n lam k v e))) in
  inr.
    (tr (Code n) (Valid n lam) (k, (v, inr. e)) (t_door n lam k v (inl. j))
       (inv (Code n) (t_door n lam k v (inl. j)) (k, (v, inr. e)) tc)
       (val .fst, (entry_none n (v (e .fst)) free, val .snd .cond)),
     (cat (Code n) (t_move n lam (t_door n lam k v (inl. j)))
        (t_door n lam k v (inr. e)) (k, (v, inl. j)) (ap (t_move n lam) tc)
        back,
      E ↦
        no_inl_eq_inr (Fin (suc. n)) (Label n) j e
          (inv (Door n) (inr. e) (inl. j)
             (cat (Code n) (k, (v, inr. e)) (t_door n lam k v (inl. j))
                  (k, (v, inl. j))
                  (inv (Code n) (t_door n lam k v (inl. j))
                     (k, (v, inr. e)) tc) E
              .snd
              .snd))))

def t_step_pos (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (j : Fin (suc. n)) (val : Valid n lam (k, (v, inl. j)))
  : TStep n lam k v (inl. j)
  ≔ match bool_cases (in_flag n v (lab n lam v j)) [
| inl. hin ↦ t_step_pair n lam k v j val hin
| inr. hout ↦ match bool_cases (entry_used n (v (lab n lam v j .fst))) [
  | inl. used ↦ t_step_comp n lam k v j val hout used
  | inr. free ↦ t_step_leave n lam k v j val hout free]]

def t_step_start (n : Nat) (lam : SignVec n → Label n) (v : FlagMap n)
  (a : Label n) (val : Valid n lam (none., (v, inr. a)))
  : TStep n lam none. v (inr. a)
  ≔
  let w
    ≔ found_from_count (suc. n) (hit n lam none. v a)
        (count_self n lam none. v a (val .snd .cond)
           (ap (o ↦ in_entry n o (a .snd)) (val .snd .unused)))
        (search (suc. n) (hit n lam none. v a)) in
  let a0 : Id (Label n) (lam (sv_zero n)) a ≔ calc
    lam (sv_zero n)
    = lab n lam v none.
        by ← ap lam (prefix_zero n v)
    = lab n lam v (w .fst)
        by ← ap (lab n lam v)
               (fin_none_from_le n (w .fst)
                  (within_from_hit n lam none. v a (w .fst) (w .snd)))
    = a
        by lab_from_hit n lam none. v a (w .fst) (w .snd) ∎ in
  inl.
    (bool_case_true (Code n) (fin_eqb (suc. n) none. none.)
       (none., (v, inr. a))
       (t_app_from n lam none. v a (search (suc. n) (hit n lam none. v a)))
       (fin_eqb_from_id (suc. n) none. none. (refl (none. : Fin (suc. n)))),
     inl.
       (refl (none. : Fin (suc. n)),
        (funext (Fin n) (Entry n) v (flag_empty n)
           (c ↦ entry_none_below n (v c) (val .fst .below c)),
         inr. (inv (Label n) (lam (sv_zero n)) a a0))))

def t_step_app (n : Nat) (lam : SignVec n → Label n) (k0 : Fin n)
  (v : FlagMap n) (a : Label n) (val : Valid n lam (some. k0, (v, inr. a)))
  : TStep n lam (some. k0) v (inr. a)
  ≔
  let k : Fin (suc. n) ≔ some. k0 in
  let started : Not (Id (Fin (suc. n)) k none.)
    ≔ x ↦ no_some_eq_none (Fin n) k0 x in
  let out : Id Bool (in_flag n v a) false.
    ≔ ap (o ↦ in_entry n o (a .snd)) (val .snd .unused) in
  let cnt : Id Nat (label_count n lam k v a) 1
    ≔ count_self n lam k v a (val .snd .cond) out in
  let w
    ≔ found_from_count (suc. n) (hit n lam k v a) cnt
        (search (suc. n) (hit n lam k v a)) in
  let p : Fin (suc. n) ≔ w .fst in
  let lab_p : Id (Label n) (lab n lam v p) a
    ≔ lab_from_hit n lam k v a p (w .snd) in
  let within_p ≔ within_from_hit n lam k v a p (w .snd) in
  let cond_p : DoorCond n lam k v (lab n lam v p)
    ≔ door_cond_rw n lam k v a (lab n lam v p)
        (inv (Label n) (lab n lam v p) a lab_p) (val .snd .cond) in
  let tc : Id (Code n) (t_door n lam k v (inr. a)) (k, (v, inl. p))
    ≔ cat (Code n) (t_door n lam k v (inr. a))
        (t_app_from n lam k v a (search (suc. n) (hit n lam k v a)))
        (k, (v, inl. p))
        (bool_case_false (Code n) (fin_eqb (suc. n) k none.)
           (k, (v, inr. a))
           (t_app_from n lam k v a (search (suc. n) (hit n lam k v a)))
           (fin_eqb_from_ne (suc. n) k none. started))
        (t_app_found n lam k v a p (w .snd) cnt
           (search (suc. n) (hit n lam k v a))) in
  let free : Id Bool (entry_used n (v (lab n lam v p .fst))) false.
    ≔ cat Bool (entry_used n (v (lab n lam v p .fst)))
        (entry_used n (v (a .fst))) false.
        (ap (l ↦ entry_used n (v (l .fst))) lab_p)
        (ap (entry_used n) (val .snd .unused)) in
  let back : Id (Code n) (t_door n lam k v (inl. p)) (k, (v, inr. a))
    ≔ calc
    t_door n lam k v (inl. p)
    = bool_case (Code n) (entry_used n (v (lab n lam v p .fst)))
        (k, (v, inl. p)) (k, (v, inr. (lab n lam v p)))
        by t_pos_empty n lam k v p
             (cat Nat (count_except n lam k v (lab n lam v p) p)
                (bool_nat (in_flag n v (lab n lam v p))) zero.
                (except_from_door n lam k v p within_p cond_p
                   (lab n lam v p))
                (ap bool_nat
                   (cat Bool (in_flag n v (lab n lam v p)) (in_flag n v a)
                      false. (ap (in_flag n v) lab_p) out)))
             (search (suc. n) (other_pos n lam k v p))
    = (k, (v, inr. (lab n lam v p)))
        by bool_case_false (Code n) (entry_used n (v (lab n lam v p .fst)))
             (k, (v, inl. p)) (k, (v, inr. (lab n lam v p))) free
    = (k, (v, inr. a))
        by (refl k, (refl v, inr. lab_p)) ∎ in
  inr.
    (tr (Code n) (Valid n lam) (k, (v, inl. p)) (t_door n lam k v (inr. a))
       (inv (Code n) (t_door n lam k v (inr. a)) (k, (v, inl. p)) tc)
       (val .fst, (within_p, started, cond_p)),
     (cat (Code n) (t_move n lam (t_door n lam k v (inr. a)))
        (t_door n lam k v (inl. p)) (k, (v, inr. a)) (ap (t_move n lam) tc)
        back,
      E ↦
        no_inl_eq_inr (Fin (suc. n)) (Label n) p a
          (cat (Code n) (k, (v, inl. p)) (t_door n lam k v (inr. a))
               (k, (v, inr. a))
               (inv (Code n) (t_door n lam k v (inr. a)) (k, (v, inl. p))
                  tc) E
           .snd
           .snd)))

def t_step (n : Nat) (lam : SignVec n → Label n) (k : Fin (suc. n))
  (v : FlagMap n) (d : Door n) (val : Valid n lam (k, (v, d)))
  : TStep n lam k v d
  ≔ match d [
| inl. j ↦ t_step_pos n lam k v j val
| inr. a ↦ match k [
  | none. ↦ t_step_start n lam v a val
  | some. k0 ↦ t_step_app n lam k0 v a val]]

{` T is an involution, and it fixes every code that R fixes. `}
def t_valid_eq (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (h : Valid n lam c)
  : Id (Code n) (tucker_t n lam c) (t_move n lam c)
  ≔ bool_case_true (Code n) (valid_b n lam c) (t_move n lam c) c
      (decide_yes (Valid n lam c) (valid_dec n lam c) h)

def t_invalid_eq (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (h : Not (Valid n lam c))
  : Id (Code n) (tucker_t n lam c) c
  ≔ bool_case_false (Code n) (valid_b n lam c) (t_move n lam c) c
      (decide_no (Valid n lam c) (valid_dec n lam c) h)

def t_invol (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  : Id (Code n) (tucker_t n lam (tucker_t n lam c)) c
  ≔ match valid_dec n lam c [
| inl. h ↦ match t_step n lam (c .fst) (c .snd .fst) (c .snd .snd) h [
  | inl. fx ↦
      let E : Id (Code n) (tucker_t n lam c) c
        ≔ cat (Code n) (tucker_t n lam c) (t_move n lam c) c
            (t_valid_eq n lam c h) (fx .fst) in
      cat (Code n) (tucker_t n lam (tucker_t n lam c)) (tucker_t n lam c) c
        (ap (tucker_t n lam) E) E
  | inr. mv ↦ calc
      tucker_t n lam (tucker_t n lam c)
      = tucker_t n lam (t_move n lam c)
          by ap (tucker_t n lam) (t_valid_eq n lam c h)
      = t_move n lam (t_move n lam c)
          by t_valid_eq n lam (t_move n lam c) (mv .fst)
      = c
          by mv .snd .fst ∎]
| inr. nh ↦
    cat (Code n) (tucker_t n lam (tucker_t n lam c)) (tucker_t n lam c) c
      (ap (tucker_t n lam) (t_invalid_eq n lam c nh))
      (t_invalid_eq n lam c nh)]

def r_fixed_t_fixed (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (e : Id (Code n) (tucker_r n lam c) c)
  : Id (Code n) (tucker_t n lam c) c
  ≔ match valid_dec n lam c [
| inl. h ↦ match r_moves_valid n lam c h e [ ]
| inr. nh ↦ t_invalid_eq n lam c nh]

{` The start is valid, and T fixes it. `}
def start_cond (n : Nat) (lam : SignVec n → Label n)
  : DoorCond n lam none. (flag_empty n) (lam (sv_zero n))
  ≔ l ↦
    cat Nat
      (nat_add (bool_nat (label_eqb n (lam (sv_zero n)) l))
         (fin_sum n (vzero n)))
      (bool_nat (label_eqb n (lam (sv_zero n)) l))
      (nat_add zero. (bool_nat (label_eqb n (lam (sv_zero n)) l)))
      (ap (nat_add (bool_nat (label_eqb n (lam (sv_zero n)) l)))
         (fin_sum_zero n))
      (inv Nat (nat_add zero. (bool_nat (label_eqb n (lam (sv_zero n)) l)))
         (bool_nat (label_eqb n (lam (sv_zero n)) l))
         (nat_add_zero_left (bool_nat (label_eqb n (lam (sv_zero n)) l))))

def start_valid (n : Nat) (lam : SignVec n → Label n)
  : Valid n lam (start_code n lam)
  ≔ (
  (c ↦ (), c c' q h h' ↦ match h [ ], q lt ↦ match lt [ ]),
  (refl (none. : Entry n), start_cond n lam))

def t_start (n : Nat) (lam : SignVec n → Label n)
  : Id (Code n) (tucker_t n lam (start_code n lam)) (start_code n lam)
  ≔ cat (Code n) (tucker_t n lam (start_code n lam))
      (t_move n lam (start_code n lam)) (start_code n lam)
      (t_valid_eq n lam (start_code n lam) (start_valid n lam))
      (bool_case_true (Code n) (fin_eqb (suc. n) none. none.)
         (start_code n lam)
         (t_app_from n lam none. (flag_empty n) (lam (sv_zero n))
            (search (suc. n)
               (hit n lam none. (flag_empty n) (lam (sv_zero n)))))
         (fin_eqb_from_id (suc. n) none. none.
            (refl (none. : Fin (suc. n)))))

{` The ball form. `}
def tucker_from_fixed (n : Nat) (lam : SignVec n → Label n) (c : Code n)
  (ns : Not (Id (Code n) c (start_code n lam)))
  (tf : Id (Code n) (tucker_t n lam c) c)
  (rm : Not (Id (Code n) (tucker_r n lam c) c))
  : Complementary n n lam
  ≔ match valid_dec n lam c [
| inl. h ↦ match t_step n lam (c .fst) (c .snd .fst) (c .snd .snd) h [
  | inl. fx ↦ match fx .snd [ inl. es ↦ match ns es [ ] | inr. cp ↦ cp ]
  | inr. mv ↦
    match
      mv
      .snd
      .snd
        (cat (Code n) (t_move n lam c) (tucker_t n lam c) c
           (inv (Code n) (tucker_t n lam c) (t_move n lam c)
              (t_valid_eq n lam c h)) tf) [ ]]
| inr. nh ↦ match rm (r_invalid_eq n lam c nh) [ ]]

def tucker_ball (n : Nat) (lam : SignVec n → Label n)
  (anti : Antipodal n n lam)
  : Complementary n n lam
  ≔
  let x
    ≔ another_fixed_point (Code n) (code_size n) (card_code n)
        (tucker_t n lam) (tucker_r n lam) (t_invol n lam)
        (r_invol n lam anti) (r_fixed_t_fixed n lam) (start_code n lam)
        (t_start n lam)
        (r_moves_valid n lam (start_code n lam) (start_valid n lam)) in
  tucker_from_fixed n lam (x .fst) (x .snd .fst) (x .snd .snd .fst)
    (x .snd .snd .snd)

{` The octahedral form. `}
def sign_dec (o : Option Bool)
  : Dec (Pair Bool (b ↦ Id (Option Bool) o (some. b)))
  ≔ match o [
| none. ↦ inr. (w ↦ no_none_eq_some Bool (w .fst) (w .snd))
| some. b ↦ inl. (b, refl (some. b : Option Bool))]

def nonzero_dec (n : Nat) (x : SignVec n) : Dec (Nonzero n x)
  ≔ dec_pair_from_search n
      (i ↦ Pair Bool (b ↦ Id (Option Bool) (x i) (some. b)))
      (fin_search n (i ↦ Pair Bool (b ↦ Id (Option Bool) (x i) (some. b)))
         (i ↦ sign_dec (x i)))

def nonzero_neg (n : Nat) (x : SignVec n) (nz : Nonzero n x)
  : Nonzero n (sv_neg n x)
  ≔ (nz .fst, (bnot (nz .snd .fst), ap sign_neg (nz .snd .snd)))

def nonzero_extends (n : Nat) (x y : SignVec n) (ext : SvExtends n x y)
  (nz : Nonzero n x)
  : Nonzero n y
  ≔ (nz .fst, (nz .snd .fst, ext (nz .fst) (nz .snd .fst) (nz .snd .snd)))

def label_embed (m : Nat) (l : Label m) : Label (suc. m) ≔ (
  some. (l .fst),
  l .snd)

def label_embed_injective (m : Nat) (l l' : Label m)
  (e : Id (Label (suc. m)) (label_embed m l) (label_embed m l'))
  : Id (Label m) l l'
  ≔ (some_injective (Fin m) (l .fst) (l' .fst) (e .fst), e .snd)

def octa_label_from (n m : Nat) (lam : SignVec n → Label m) (x : SignVec n)
  (d : Dec (Nonzero n x))
  : Label (suc. m)
  ≔ match d [ inl. _ ↦ label_embed m (lam x) | inr. _ ↦ (none., true.) ]

{` The labelling of the ball that extends λ, with the label +N at 0. `}
def octa_label (n m : Nat) (lam : SignVec n → Label m) (x : SignVec n)
  : Label (suc. m)
  ≔ octa_label_from n m lam x (nonzero_dec n x)

def octa_label_nonzero (n m : Nat) (lam : SignVec n → Label m)
  (x : SignVec n) (nz : Nonzero n x) (d : Dec (Nonzero n x))
  : Id (Label (suc. m)) (octa_label_from n m lam x d)
      (label_embed m (lam x))
  ≔ match d [
| inl. _ ↦ refl (label_embed m (lam x))
| inr. z ↦ match z nz [ ]]

def octa_label_zero (n m : Nat) (lam : SignVec n → Label m) (x : SignVec n)
  (z : Not (Nonzero n x)) (d : Dec (Nonzero n x))
  : Id (Label (suc. m)) (octa_label_from n m lam x d) (none., true.)
  ≔ match d [
| inl. nz ↦ match z nz [ ]
| inr. _ ↦ refl ((none., true.) : Label (suc. m))]

def octa_anti (n m : Nat) (lam : SignVec n → Label m)
  (anti : Antipodal n m lam)
  : Antipodal n (suc. m) (octa_label n m lam)
  ≔ x nz ↦ calc
  octa_label n m lam (sv_neg n x)
  = label_embed m (lam (sv_neg n x))
      by octa_label_nonzero n m lam (sv_neg n x) (nonzero_neg n x nz)
           (nonzero_dec n (sv_neg n x))
  = label_embed m (label_neg m (lam x))
      by ap (label_embed m) (anti x nz)
  = label_neg (suc. m) (octa_label n m lam x)
      by ← ap (label_neg (suc. m))
             (octa_label_nonzero n m lam x nz (nonzero_dec n x)) ∎

{` A complementary edge: nonzero sign vectors x and y, with y extending x,
whose labels are opposite. `}
def ComplementaryEdge (n m : Nat) (lam : SignVec n → Label m) : Type
  ≔ sig (
  low : SignVec n,
  high : SignVec n,
  nonzero : Nonzero n low,
  below : SvExtends n low high,
  opposite : Id (Label m) (lam high) (label_neg m (lam low)) )

def edge_from_ball (n m : Nat) (lam : SignVec n → Label m)
  (cp : Complementary n (suc. m) (octa_label n m lam))
  : ComplementaryEdge n m lam
  ≔ match nonzero_dec n (cp .low) [
| inl. nzl ↦ (
    cp .low,
    cp .high,
    nzl,
    cp .below,
    label_embed_injective m (lam (cp .high)) (label_neg m (lam (cp .low)))
      (calc
         label_embed m (lam (cp .high))
         = octa_label n m lam (cp .high)
             by ← octa_label_nonzero n m lam (cp .high)
                    (nonzero_extends n (cp .low) (cp .high) (cp .below) nzl)
                    (nonzero_dec n (cp .high))
         = label_neg (suc. m) (octa_label n m lam (cp .low))
             by cp .opposite
         = label_embed m (label_neg m (lam (cp .low)))
             by ap (label_neg (suc. m))
                  (octa_label_nonzero n m lam (cp .low) nzl
                     (nonzero_dec n (cp .low))) ∎))
| inr. zl ↦
    let opp
      : Id (Label (suc. m)) (octa_label n m lam (cp .high)) (none., false.)
      ≔ cat (Label (suc. m)) (octa_label n m lam (cp .high))
          (label_neg (suc. m) (octa_label n m lam (cp .low)))
          (none., false.) (cp .opposite)
          (ap (label_neg (suc. m))
             (octa_label_zero n m lam (cp .low) zl
                (nonzero_dec n (cp .low)))) in
    match nonzero_dec n (cp .high) [
    | inl. nzh ↦
      match
        no_some_eq_none (Fin m) (lam (cp .high) .fst)
          (cat (Label (suc. m)) (label_embed m (lam (cp .high)))
             (octa_label n m lam (cp .high)) (none., false.)
             (inv (Label (suc. m)) (octa_label n m lam (cp .high))
                (label_embed m (lam (cp .high)))
                (octa_label_nonzero n m lam (cp .high) nzh
                   (nonzero_dec n (cp .high)))) opp .fst) [ ]
    | inr. zh ↦
      match
        no_true_eq_false
          (cat (Label (suc. m)) (none., true.)
             (octa_label n m lam (cp .high)) (none., false.)
             (inv (Label (suc. m)) (octa_label n m lam (cp .high))
                (none., true.)
                (octa_label_zero n m lam (cp .high) zh
                   (nonzero_dec n (cp .high)))) opp .snd) [ ]]]

{` The octahedral Tucker lemma. `}
def tucker_octahedral (m : Nat) (lam : SignVec (suc. m) → Label m)
  (anti : Antipodal (suc. m) m lam)
  : ComplementaryEdge (suc. m) m lam
  ≔ edge_from_ball (suc. m) m lam
      (tucker_ball (suc. m) (octa_label (suc. m) m lam)
         (octa_anti (suc. m) m lam anti))

{` Sharpness. With labels ±1, …, ±N the lemma fails: label each nonzero
sign vector by its first nonzero coordinate and the sign there. The
labelling is antipodal, and an extension keeps the first nonzero
coordinate of a vector or moves it earlier, so no two labels on an
edge are opposite. `}
def first_label_at (m : Nat) (h : Option Bool) (t : SignVec m)
  : Label (suc. m)
  ≔ match h [
| some. b ↦ (none., b)
| none. ↦ match m [
  | zero. ↦ (none., true.)
  | suc. m' ↦
      label_embed (suc. m') (first_label_at m' (t none.) (i ↦ t (some. i)))]]

def first_label (m : Nat) (x : SignVec (suc. m)) : Label (suc. m)
  ≔ first_label_at m (x none.) (i ↦ x (some. i))

def nonzero_split_at (m : Nat) (t : SignVec (suc. m)) (i : Fin (suc. m))
  (w : Pair Bool (b ↦ Id (Option Bool) (t i) (some. b)))
  : Sum (Pair Bool (b ↦ Id (Option Bool) (t none.) (some. b)))
      (Nonzero m (j ↦ t (some. j)))
  ≔ match i [ none. ↦ inl. w | some. j ↦ inr. (j, w) ]

def nonzero_rest (m : Nat) (t : SignVec (suc. m))
  (nz : Sum (Pair Bool (b ↦ Id (Option Bool) none. (some. b)))
          (Nonzero (suc. m) t))
  : Sum (Pair Bool (b ↦ Id (Option Bool) (t none.) (some. b)))
      (Nonzero m (j ↦ t (some. j)))
  ≔ match nz [
| inl. w ↦ match no_none_eq_some Bool (w .fst) (w .snd) [ ]
| inr. z ↦ nonzero_split_at m t (z .fst) (z .snd)]

def nonzero_none_zero (t : SignVec zero.)
  (nz : Sum (Pair Bool (b ↦ Id (Option Bool) none. (some. b)))
          (Nonzero zero. t))
  : Empty
  ≔ match nz [
| inl. w ↦ no_none_eq_some Bool (w .fst) (w .snd)
| inr. z ↦ match z .fst [ ]]

def first_label_at_neg (m : Nat) (h : Option Bool) (t : SignVec m)
  (nz : Sum (Pair Bool (b ↦ Id (Option Bool) h (some. b))) (Nonzero m t))
  : Id (Label (suc. m)) (first_label_at m (sign_neg h) (sv_neg m t))
      (label_neg (suc. m) (first_label_at m h t))
  ≔ match h [
| some. b ↦ refl ((none., bnot b) : Label (suc. m))
| none. ↦ match m [
  | zero. ↦ match nonzero_none_zero t nz [ ]
  | suc. m' ↦
      ap (label_embed (suc. m'))
        (first_label_at_neg m' (t none.) (i ↦ t (some. i))
           (nonzero_rest m' t nz))]]

def first_label_anti (m : Nat)
  : Antipodal (suc. m) (suc. m) (first_label m)
  ≔ x nz ↦
    first_label_at_neg m (x none.) (i ↦ x (some. i))
      (nonzero_split_at m x (nz .fst) (nz .snd))

def first_no_edge (m : Nat) (h h' : Option Bool) (t t' : SignVec m)
  (eh : Sum (Id (Option Bool) h none.) (Id (Option Bool) h h'))
  (et : SvExtends m t t')
  (nz : Sum (Pair Bool (b ↦ Id (Option Bool) h (some. b))) (Nonzero m t))
  (opp : Id (Label (suc. m)) (first_label_at m h' t')
           (label_neg (suc. m) (first_label_at m h t)))
  : Empty
  ≔ match h, h' [
| some. b, some. b' ↦ match eh [
  | inl. e ↦ no_some_eq_none Bool b e
  | inr. e ↦
      no_bnot_eq_self b
        (cat Bool (bnot b) b' b (inv Bool b' (bnot b) (opp .snd))
           (inv Bool b b' (some_injective Bool b b' e)))]
| some. b, none. ↦ match eh [
  | inl. e ↦ no_some_eq_none Bool b e
  | inr. e ↦ no_some_eq_none Bool b e]
| none., some. _ ↦ match m [
  | zero. ↦ nonzero_none_zero t nz
  | suc. m' ↦
      no_none_eq_some (Fin (suc. m'))
        (first_label_at m' (t none.) (i ↦ t (some. i)) .fst) (opp .fst)]
| none., none. ↦ match m [
  | zero. ↦ nonzero_none_zero t nz
  | suc. m' ↦
      first_no_edge m' (t none.) (t' none.) (i ↦ t (some. i))
        (i ↦ t' (some. i)) (sum_from_agree (t none.) (t' none.) (et none.))
        (i ↦ et (some. i)) (nonzero_rest m' t nz)
        (label_embed_injective (suc. m')
           (first_label_at m' (t' none.) (i ↦ t' (some. i)))
           (label_neg (suc. m')
              (first_label_at m' (t none.) (i ↦ t (some. i)))) opp)]]

def first_label_no_edge (m : Nat)
  : Not (ComplementaryEdge (suc. m) (suc. m) (first_label m))
  ≔ ce ↦
    first_no_edge m (ce .low none.) (ce .high none.)
      (i ↦ ce .low (some. i)) (i ↦ ce .high (some. i))
      (sum_from_agree (ce .low none.) (ce .high none.) (ce .below none.))
      (i ↦ ce .below (some. i))
      (nonzero_split_at m (ce .low) (ce .nonzero .fst) (ce .nonzero .snd))
      (ce .opposite)

{` Keeping only the sign of the first nonzero coordinate gives an
antipodal labelling with the one label pair ±1, so for N ≥ 2 the lemma
applies to it. `}
def first_sign_label (m : Nat) (x : SignVec (suc. (suc. m)))
  : Label (suc. m)
  ≔ (none., first_label (suc. m) x .snd)

def first_sign_anti (m : Nat)
  : Antipodal (suc. (suc. m)) (suc. m) (first_sign_label m)
  ≔ x nz ↦ (
  refl (none. : Fin (suc. m)),
  first_label_anti (suc. m) x nz .snd)

def first_sign_edge (m : Nat)
  : ComplementaryEdge (suc. (suc. m)) (suc. m) (first_sign_label m)
  ≔ tucker_octahedral (suc. m) (first_sign_label m) (first_sign_anti m)

{` The proof computes. For N = 1, label 0 and − with +1 and + with −1:
the one complementary pair is 0 and +, and tucker_ball finds it. `}
def one_label_at (o : Option Bool) : Label 1 ≔ match o [
| none. ↦ (none., true.)
| some. b ↦ (none., bnot b)]

def one_label (x : SignVec 1) : Label 1 ≔ one_label_at (x none.)

def one_label_at_neg (o : Option Bool)
  (nz : Pair Bool (b ↦ Id (Option Bool) o (some. b)))
  : Id (Label 1) (one_label_at (sign_neg o)) (label_neg 1 (one_label_at o))
  ≔ match o [
| none. ↦ match no_none_eq_some Bool (nz .fst) (nz .snd) [ ]
| some. b ↦ refl ((none., bnot (bnot b)) : Label 1)]

def head_nonzero (t : SignVec 1) (i : Fin 1)
  (w : Pair Bool (b ↦ Id (Option Bool) (t i) (some. b)))
  : Pair Bool (b ↦ Id (Option Bool) (t none.) (some. b))
  ≔ match i [ none. ↦ w | some. j ↦ match j [ ] ]

def one_label_anti : Antipodal 1 1 one_label
  ≔ x nz ↦ one_label_at_neg (x none.) (head_nonzero x (nz .fst) (nz .snd))

def one_pair : Complementary 1 1 one_label
  ≔ tucker_ball 1 one_label one_label_anti

def one_pair_computes
  : Prod (Id (Option Bool) (one_pair .low none.) none.)
      (Id (Option Bool) (one_pair .high none.) (some. true.))
  ≔ (refl (none. : Option Bool), refl (some. true. : Option Bool))
