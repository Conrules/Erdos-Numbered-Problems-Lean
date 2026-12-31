import ErdosGraph3.Q3Bits
import ErdosGraph3.SevenDoubleProjection

/-!
# Erdős 576. Projecting the six faces of the cube

Use the Boolean three-cube with the one-coordinate adjacency
predicate of Formal Conjectures. Index opposite vertices alike.
In every square one diagonal must collapse under a projection
to a four-cycle-free base. When every fibre has size at most
three, a full cube forces a six-cycle between two fibres.

For the mixed replacement method see also the note
"A lower-bound construction for the cube", Theorem 3,
https://hexagonmath.org/pdf/2612.00032v1 .
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {V U : Type*} {G : SimpleGraph V} {π : V → U}
  {a b c d x y z w : V} {i j k l : Fin 4}

def evenWord : Fin 4 → Fin 3 → Bool :=
  ![word false false false,word true true false,word true false true,word false true true]

def oddWord : Fin 4 → Fin 3 → Bool :=
  ![word true true true,word false false true,word false true false,word true false false]

lemma even_inj : Function.Injective evenWord := by
  have h : ∀ i : Fin 4, index (evenWord i) = .inl i := by decide
  intro i j e
  exact Sum.inl.inj ((h i).symm.trans ((congrArg index e).trans (h j)))

lemma odd_inj : Function.Injective oddWord := by
  have h : ∀ i : Fin 4, index (oddWord i) = .inr i := by decide
  intro i j e
  exact Sum.inr.inj ((h i).symm.trans ((congrArg index e).trans (h j)))

lemma cross (h : i ≠ j) : Q3.Adj (evenWord i) (oddWord j) := by
  have t : ∀ i j : Fin 4, i ≠ j →
      #(univ.filter fun a => evenWord i a ≠ oddWord j a) = 1 := by decide
  exact t _ _ h

def Same (f : Fin 4 → U) (i j k : Fin 4) := f i = f j ∧ f i = f k

def All (f : Fin 4 → U) := Same f 0 1 2 ∧ f 0 = f 3

lemma faces {f g : Fin 4 → U} (r : ¬All f) (s : ¬All g)
    (a : f 0 = f 1 ∨ g 2 = g 3) (b : f 0 = f 2 ∨ g 1 = g 3)
    (c : f 0 = f 3 ∨ g 1 = g 2) (d : f 1 = f 2 ∨ g 0 = g 3)
    (e : f 1 = f 3 ∨ g 0 = g 2) (h : f 2 = f 3 ∨ g 0 = g 1) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Same f i j k ∧ Same g i j k := by
  have u : (Same f 0 1 2 ∧ Same g 0 1 2) ∨ (Same f 0 1 3 ∧ Same g 0 1 3) ∨
      (Same f 0 2 3 ∧ Same g 0 2 3) ∨ (Same f 1 2 3 ∧ Same g 1 2 3) := by
    unfold All Same at *
    grind
  rcases u with u|u|u|u
  · exact ⟨0,1,2,by decide,by decide,by decide,u⟩
  · exact ⟨0,1,3,by decide,by decide,by decide,u⟩
  · exact ⟨0,2,3,by decide,by decide,by decide,u⟩
  exact ⟨1,2,3,by decide,by decide,by decide,u⟩

#print axioms cross
#print axioms faces
end Bounds576
