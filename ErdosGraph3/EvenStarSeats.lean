import ErdosGraph3.EvenSplitLower

/-!
# Two stars per round

Split each of d groups into two halves. Between groups
i < j use round i for equal bits and round j for opposite
bits. In round r, the two halves of group r are centres
of vertex-disjoint stars, each with d−1 leaf halves.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ}

abbrev Site (d : ℕ) (V : Type) := Fin d × Bool × V

def wins (x y : Site d V) : Prop :=
  if x.2.1 = y.2.1 then x.1 < y.1 else y.1 < x.1

def bit (r : Fin d) (x : Site d V) : Bool :=
  if x.1 < r then !x.2.1 else x.2.1

def seat (r : Fin d) (x : Site d V) : V ⊕ (Fin d × V) :=
  if x.1 = r then .inl x.2.2 else .inr (x.1,x.2.2)

variable {x y : Site d V} {r : Fin d}

lemma flip (e : x.1 ≠ y.1) : wins x y ↔ ¬wins y x := by
  by_cases h : x.2.1 = y.2.1
  · rw [wins,wins,if_pos h,if_pos h.symm,not_lt]
    exact lt_iff_le_not_ge.trans ⟨fun z => z.1,fun a => ⟨a,fun b => e (le_antisymm a b)⟩⟩
  rw [wins,wins,if_neg h,if_neg (Ne.symm h),not_lt]
  exact lt_iff_le_not_ge.trans ⟨fun z => z.1,fun a => ⟨a,fun b => e (le_antisymm b a)⟩⟩

lemma same_bit (e : wins x y) : bit x.1 x = bit x.1 y := by
  unfold wins at e
  split at e
  next h => simp [bit,not_lt.mpr e.le,h]
  next h =>
    simp only [bit,lt_irrefl,if_false,if_pos e]
    cases a : x.2.1 <;> cases b : y.2.1 <;> simp [a,b] at h ⊢

lemma recover (a : seat r x = seat r y) (e : bit r x = bit r y) : x = y := by
  unfold seat at a
  split at a <;> split at a <;> try contradiction
  · rename_i i j
    have w := i.trans j.symm
    simp only [bit,i,j,lt_irrefl,if_false] at e
    exact Prod.ext w (Prod.ext e (Sum.inl.inj a))
  have a := Prod.mk.inj (Sum.inr.inj a)
  rw [bit,bit,a.1] at e
  split at e <;> exact Prod.ext a.1 (Prod.ext (by simpa using e) a.2)
#print axioms flip
#print axioms same_bit
#print axioms recover
end Bounds555.Star
