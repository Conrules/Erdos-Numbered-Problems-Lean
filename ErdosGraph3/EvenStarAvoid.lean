import ErdosGraph3.EvenStarRounds

/-!
# No monochromatic 2d-cycle crosses the groups

The round of a hypothetical monochromatic cycle is fixed.
In that component the d line indices of the base polygon
must all coincide, so its d distinct copies would need d
different noncentral groups. There are only d−1.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ} [NeZero d]

variable {f : V → V → C}

lemma free (r : Fin d) (c : C) (w : Flat (fun x y => f x y = c) d) :
    (cycleGraph (2*d)).Free (graph (relation f r c)) := by
  intro h
  obtain ⟨p,l,e,u,i⟩ := positions h
  have v : Polygon (fun x y => f x y = c) p (Prod.snd ∘ l) :=
    fun j => ⟨(e j).1.2,(e j).2.2⟩
  have a := w v u
  have t : Injective (Prod.fst ∘ l) := fun _ _ h => i (Prod.ext h (a _ _))
  obtain ⟨j,b⟩ := (Finite.injective_iff_surjective.mp t) r
  exact (e j).1.1 b

theorem across (w : ∀ c, Flat (fun x y => f x y = c) d) :
    Across d Prod.fst (rounds (d := d) f) := by
  refine ⟨fun _ _ => turn,?_⟩
  intro p i b a e
  obtain ⟨r,c⟩ := a
  have t (j) := join (b j) (e j)
  have v := Bounds572.induction (fun j => bit r (p j) = bit r (p 0)) rfl
    (fun j h => (t j).1.symm.trans h)
  have u : Injective (seat r ∘ p) :=
    fun x y h => i (recover h ((v x).trans (v y).symm))
  exact free r c (w c) (from_wheel u (fun j => (t j).2))
#print axioms free
#print axioms across
end Bounds555.Star
