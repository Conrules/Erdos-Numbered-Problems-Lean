import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A four-vertex certificate for eleven colours

In a tuple (x,y,z,w) denote the colours by
  a = xy, b = xz, c = xw, d = yz, e = yw, f = zw.
The root edge is xy. The two columns are p = (b,d), q = (c,e).
The coefficient search only suggests the integers below. The finite
inequality and the three Gram identities are checked in Lean.
-/

namespace Bounds811.Four
abbrev C := Fin 11
abbrev Col := C × C

def arm (a : C) (p : Col) : C :=
  if a = p.1 then p.2 else if a = p.2 then p.1 else a

def orientation (a : C) (p : Col) : ℤ := if a = p.1 then 1 else -1

def spoke (a : C) (p q : Col) : ℤ :=
  if a = arm a p then 0 else if a = arm a q then 0 else
    (if arm a p = arm a q then 9 else -1) * orientation a p * orientation a q

def free (a : C) (p : Col) : Bool :=
  !(a == p.1 || a == p.2 || p.1 == p.2)

def aligned (p q : Col) : Bool := p.1 == q.1 && p.2 == q.2
def flipped (p q : Col) : Bool := p.1 == q.2 && p.2 == q.1
def parallelSide (p q : Col) : Bool := p.1 == q.1 || p.2 == q.2
def oppositeSide (p q : Col) : Bool := p.1 == q.2 || p.2 == q.1

def evenPart (a : C) (p q : Col) : ℤ :=
  if free a p && free a q then
    if aligned p q || flipped p q then 56
    else if parallelSide p q || oppositeSide p q then -7 else 2
  else 0

def oddPart (a : C) (p q : Col) : ℤ :=
  if free a p && free a q then
    if aligned p q then 8 else if flipped p q then -8
    else if parallelSide p q then -1 else if oppositeSide p q then 1 else 0
  else 0

def kernel (a : C) (p q : Col) : ℤ :=
  444917*spoke a p q + 169400*evenPart a p q + 601370*oddPart a p q

def delta (i c : C) : ℤ := if i = c then 10 else -1

def correction (a b d c : C) : ℤ :=
  if a = b then
    if a = d then -900*delta a c else -187306*delta a c + 675290*delta d c
  else if a = d then -98844*delta a c - 559590*delta b c
  else if b = d then 0 else -2068460*delta a c - 675290*delta d c

def score (a b c d e _f : C) : ℤ :=
  9000 + correction a b d c + kernel a (b,d) (c,e)

def colourPair (σ : Equiv.Perm C) (p : Col) : Col := (σ p.1,σ p.2)

theorem eq_bool (σ : Equiv.Perm C) (i j : C) : (σ i == σ j) = (i == j) := by
  by_cases h : i = j
  · simp [h]
  · simp [h]

theorem arm_perm (σ : Equiv.Perm C) (a : C) (p : Col) :
    arm (σ a) (colourPair σ p) = σ (arm a p) := by
  simp only [arm,colourPair,EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

theorem spoke_perm (σ : Equiv.Perm C) (a : C) (p q : Col) :
    spoke (σ a) (colourPair σ p) (colourPair σ q) = spoke a p q := by
  simp only [spoke,arm_perm,EmbeddingLike.apply_eq_iff_eq]
  simp only [orientation,colourPair,EmbeddingLike.apply_eq_iff_eq]

theorem even_perm (σ : Equiv.Perm C) (a : C) (p q : Col) :
    evenPart (σ a) (colourPair σ p) (colourPair σ q) = evenPart a p q := by
  simp only [evenPart,free,aligned,flipped,parallelSide,oppositeSide,colourPair,eq_bool]
  rfl

theorem odd_perm (σ : Equiv.Perm C) (a : C) (p q : Col) :
    oddPart (σ a) (colourPair σ p) (colourPair σ q) = oddPart a p q := by
  simp only [oddPart,free,aligned,flipped,parallelSide,oppositeSide,colourPair,eq_bool]
  rfl

theorem score_perm (σ : Equiv.Perm C) (a b c d e f : C) :
    score (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) = score a b c d e f := by
  unfold score kernel
  rw [show (σ b,σ d) = colourPair σ (b,d) from rfl,
    show (σ c,σ e) = colourPair σ (c,e) from rfl,spoke_perm,even_perm,odd_perm]
  simp only [correction,delta,EmbeddingLike.apply_eq_iff_eq]

end Bounds811.Four
