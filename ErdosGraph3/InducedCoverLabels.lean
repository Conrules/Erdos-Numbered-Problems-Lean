import ErdosGraph3.InducedCoverApart

/-!
# Completing the labelling in the square case

The four matches on the square have three possible opposite
pairings. Together with the two residual graphs this gives the
six square patterns.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

lemma covered {g : Fin 10 → V} (h : #S = 10) (e : S ⊆ univ.image g) :
    Function.Injective g ∧ (∀ i, g i ∈ S) := by
  have u : #(univ : Finset (Fin 10)) = 10 := by simp
  have r := eq_of_subset_of_card_le e (card_image_le.trans (by rw [h,u]))
  have i : Set.InjOn g (↑(univ : Finset (Fin 10))) :=
    card_image_iff.mp (by rw [←r,h,u])
  exact ⟨fun x y => i (mem_univ x) (mem_univ y),fun x => by
    rw [r]; exact mem_image_of_mem _ (mem_univ x)⟩

lemma list_range {p : Fin 4 → V} (h : List4 T p) (e : #T = 4) : univ.image p = T := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => h.inside _) ?_
  rw [card_image_of_injective _ h.inj,card_univ,Fintype.card_fin,e]

def layout (u v : V) (p q : Fin 4 → V) : Fin 10 → V :=
  ![u,v,p 0,p 1,p 2,p 3,q 0,q 1,q 2,q 3]

lemma reach {p q : Fin 4 → V} (r : Rest G B T u v) (a : Face G A)
    (h : List4 T p) (e : List4 A q) :
    A ∪ B ⊆ univ.image (layout u v p q) := by
  have w : (univ : Finset (Fin 10)) = {0,1,2,3,4,5,6,7,8,9} := by decide
  have z : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [r.shape,←list_range h r.size,←list_range e a.card,w,z]
  intro x
  simp only [image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
  change _ → x = u ∨ x = v ∨ x = p 0 ∨ x = p 1 ∨ x = p 2 ∨ x = p 3 ∨
    x = q 0 ∨ x = q 1 ∨ x = q 2 ∨ x = q 3
  tauto

lemma last {p q : Fin 4 → V} (a : Face G A) (e : List4 A q) :
    Last G (layout u v p q) := by
  obtain ⟨x,i,m,n⟩ := Squares.opposite a (e.inside 0)
  rw [←list_range e a.card] at i
  obtain ⟨j,_,rfl⟩ := mem_image.mp i
  have z : j ≠ 0 := fun t => m (congrArg q t)
  have h (k : Fin 4) (b : k ≠ 0) (c : k ≠ j) :
      G.Adj (q 0) (q k) ∧ G.Adj (q j) (q k) :=
    ⟨Squares.cross_face a (e.inside _) (e.inside _) m n (e.inside _)
      (e.inj.ne b) (e.inj.ne c),
     Squares.cross_face a (e.inside _) (e.inside _) m.symm (fun l => n l.symm)
      (e.inside _) (e.inj.ne c) (e.inj.ne b)⟩
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
  · obtain ⟨f,g⟩ := h 2 (by decide) (by decide)
    obtain ⟨l,t⟩ := h 3 (by decide) (by decide)
    exact Or.inl ⟨f,l,g,t⟩
  · obtain ⟨f,g⟩ := h 1 (by decide) (by decide)
    obtain ⟨l,t⟩ := h 3 (by decide) (by decide)
    exact Or.inr (Or.inl ⟨f,l,g,t⟩)
  obtain ⟨f,g⟩ := h 1 (by decide) (by decide)
  obtain ⟨l,t⟩ := h 2 (by decide) (by decide)
  exact Or.inr (Or.inr ⟨f,l,g,t⟩)

#print axioms covered
#print axioms list_range
#print axioms reach
#print axioms last
end Bounds614.Packing
