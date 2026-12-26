import ErdosGraph3.FiveIndex
import ErdosGraph3.FivePack
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup

/-!
# The local inequality and its certificate data

Use the order 01, 02, 12, 03, 13, 23, 04, 14, 24 for the nine
edges of K5 minus 34. Let U count the two rainbow K4's on this
edge set. Our score has the form

  2 * sum over palette t of (v(0123,t) dot v(0124,t))
  + M(0123,04) + M(0124,03) - 2^44 U.

The sum of M over the colour of its last edge vanishes. After
averaging, each vector term contributes a sum of squares.
-/

namespace Bounds811.Five

def scale : ℤ := 17592186044416
def decode (n : ℕ) : ℤ := (n:ℤ) - 4503599627370496

structure Atlas (m : ℕ) where
  rows : ℕ → ℕ
  rowId : ℕ → ℕ
  marginal : ℕ → ℕ
  total : ℕ → ℕ

variable {m : ℕ}

def addAll : (m : ℕ) → (C m → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + addAll n (fun i => f i.succ)

theorem addAll_eq (f : C m → ℤ) : addAll m f = ∑ x, f x := by
  induction m with
  | zero => simp [C,addAll]
  | succ n ih =>
    rw [addAll,ih,Fin.sum_univ_succ]

def rain (a b c d e f : C m) : ℤ :=
  if [a,b,c,d,e,f].Nodup then 1 else 0

theorem rain_perm (σ : Equiv.Perm (C m)) (a b c d e f : C m) :
    rain (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) = rain a b c d e f := by
  simp [rain]

namespace Atlas
variable (D : Atlas m)

def vec (a b c d e f t : C m) : ℕ := D.rows (D.rowId (key7 a b c d e f t))

def price (a b c d e f t : C m) : ℤ := decode (D.marginal (key7 a b c d e f t))

def entry (a b c d e f g h i : C m) : ℤ :=
  decode (D.total (key9 a b c d e f g h i))

def pair (a b c d e f g h i : C m) : ℤ :=
  addAll m fun t => Pack.dot (D.vec a b c d e f t) (D.vec a b c g h i t)

def score (a b c d e f g h i : C m) : ℤ :=
  2 * D.pair a b c d e f g h i +
  D.price a b c d e f g + D.price a b c g h i d -
  scale * (rain a b c d e f + rain a b c g h i)

theorem vec_perm (σ : Equiv.Perm (C m)) (a b c d e f t : C m) :
    D.vec (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ t) = D.vec a b c d e f t := by
  unfold vec
  rw [key7_perm]

theorem price_perm (σ : Equiv.Perm (C m)) (a b c d e f t : C m) :
    D.price (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ t) = D.price a b c d e f t := by
  unfold price
  rw [key7_perm]

theorem entry_perm (σ : Equiv.Perm (C m)) (a b c d e f g h i : C m) :
    D.entry (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) =
    D.entry a b c d e f g h i := by
  unfold entry
  rw [key9_perm]

theorem pair_perm (σ : Equiv.Perm (C m)) (a b c d e f g h i : C m) :
    D.pair (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) =
    D.pair a b c d e f g h i := by
  rw [pair,pair,addAll_eq,addAll_eq]
  symm
  exact Fintype.sum_equiv σ _ _ fun t => by rw [D.vec_perm,D.vec_perm]

theorem score_perm (σ : Equiv.Perm (C m)) (a b c d e f g h i : C m) :
    D.score (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) =
    D.score a b c d e f g h i := by
  unfold score
  rw [D.pair_perm,D.price_perm,D.price_perm,rain_perm,rain_perm]

end Atlas
end Bounds811.Five
