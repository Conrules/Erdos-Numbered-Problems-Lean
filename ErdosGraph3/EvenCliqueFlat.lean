import ErdosGraph3.EvenCliquePoints

/-!
# All the line copies have the same label

A flat polygon determines one line. Each visit to a point
starts another segment with that label. The cases of no point
and just one point need no geometric assumption.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

variable [NeZero n] {v : Fin n → Vertex P L t}

def FlatRange (R : P → L → Prop) (k : ℕ) :=
  ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Flat R m

lemma flat_one (R : P → L → Prop) [NeZero m] (u : m = 1) : Flat R m := by
  intro _ _ _ _ i j
  rw [show i = j from Fin.ext (by omega)]

lemma follow_all (g : Wheel (host R t) v) (l : L)
    (h : ∀ j ∈ points v, lives R l (v (j+1))) (i : Fin n) (u : lives R l (v i)) :
    ∀ j, lives R l (v j) := by
  refine all_positions (C := fun j => lives R l (v j)) i u ?_
  intro j a
  by_cases b : j ∈ points v
  · exact h j b
  exact keeps (g j) (mt mem_points.mpr b) a

lemma one_line (g : Wheel (host R t) v) (u : Injective v) (w : FlatRange R k)
    (b : #(points v) ≤ k) : ∃ l, ∀ j, lives R l (v j) := by
  by_cases z : #(points v) = 0
  · have e (j : Fin n) : j ∉ points v := by simp [card_eq_zero.mp z]
    cases a : v 0 with
    | inl _ =>
      have y := mt mem_points.mpr (e 0)
      rw [a] at y
      exact (y trivial).elim
    | inr t => exact ⟨t.1,follow_all g _ (fun j b => (e j b).elim) 0 (by rw [a];exact rfl)⟩
  let m := #(points v)
  have : NeZero m := ⟨z⟩
  obtain ⟨p,l,y,i,d⟩ := extract g u (rfl : #(points v) = m)
  have h : Flat R m := by
    by_cases a : m = 1
    · exact flat_one R a
    exact w m (by have : m ≠ 0 := z;omega) b
  let f := (points v).orderEmbOfFin (rfl : #(points v) = m)
  have e (j : Fin m) : lives R (l 0).1 (v (f j+1)) := by
    have z : v (f j+1) = _ := d j
    rw [z]
    exact h i y j 0
  refine ⟨_,follow_all g _ ?_ _ (e 0)⟩
  intro j r
  have s : j ∈ Set.range f := by unfold f; rw [range_orderEmbOfFin]; exact r
  obtain ⟨o,rfl⟩ := s
  exact e o

#print axioms flat_one
#print axioms follow_all
#print axioms one_line
end Bounds572.Clique
