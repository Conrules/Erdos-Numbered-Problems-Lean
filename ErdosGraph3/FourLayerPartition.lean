import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A nonsquare cross product from four distinct nonzero squares

There are three ways to cut four elements into pairs.
The product of the three cross products is minus a nonzero square.
In particular over a field in which -1 is not a square one of
the cuts works. No search or generator is required.
-/

noncomputable section
namespace Bounds766.Layers
open Finset
open scoped Classical

variable {F : Type*} [Field F] {a b c d : F}

def cross (a b c d : F) := (a-c)*(b-c)*(a-d)*(b-d)

lemma neg_sq (neg : ¬ IsSquare (-1:F)) (u : a ≠ 0) :
    ¬ IsSquare (-(a^2)) := by
  rintro ⟨b,h⟩
  apply neg
  refine ⟨b/a, ?_⟩
  rw [div_mul_div_comm, ← h, pow_two, neg_div, div_self (mul_ne_zero u u)]

lemma cross_choice (neg : ¬ IsSquare (-1:F))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ¬ IsSquare (cross a b c d) ∨ ¬ IsSquare (cross a c b d) ∨
      ¬ IsSquare (cross a d b c) := by
  by_contra! h
  have r := (h.1.mul h.2.1).mul h.2.2
  have e : cross a b c d * cross a c b d * cross a d b c =
      -(((a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d))^2) := by
    unfold cross
    ring
  rw [e] at r
  exact neg_sq neg (by
    repeat' first | apply mul_ne_zero | apply sub_ne_zero.mpr
    all_goals assumption) r

structure Cut (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  d : F
  sa : IsSquare a
  sb : IsSquare b
  sc : IsSquare c
  sd : IsSquare d
  za : a ≠ 0
  zb : b ≠ 0
  zc : c ≠ 0
  zd : d ≠ 0
  ab : a ≠ b
  cd : c ≠ d
  test : ¬ IsSquare (cross a b c d)

lemma cut_exists (neg : ¬ IsSquare (-1:F))
    (sa : IsSquare a) (sb : IsSquare b) (sc : IsSquare c) (sd : IsSquare d)
    (za : a ≠ 0) (zb : b ≠ 0) (zc : c ≠ 0) (zd : d ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Nonempty (Cut F) := by
  rcases cross_choice neg ab ac ad bc bd cd with h|h|h
  · exact ⟨⟨a,b,c,d,sa,sb,sc,sd,za,zb,zc,zd,ab,cd,h⟩⟩
  · exact ⟨⟨a,c,b,d,sa,sc,sb,sd,za,zc,zb,zd,ac,bd,h⟩⟩
  exact ⟨⟨a,d,b,c,sa,sd,sb,sc,za,zd,zb,zc,ad,bc,h⟩⟩

#print axioms neg_sq
#print axioms cross_choice
#print axioms cut_exists
end Bounds766.Layers
