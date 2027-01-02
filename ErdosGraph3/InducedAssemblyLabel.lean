import ErdosGraph3.InducedCyclesBranches

/-!
# Realizing a construction on the specified vertex set

Transport a finite witness to Fin n, complement, and use a matching
edge bound to get the precise least value of the original problem.
-/

noncomputable section
namespace Bounds614.Assembly
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

def Witness (k n m : ℕ) := ∃ (V : Type) (G : SimpleGraph V) (S : Finset V),
  Avoids G S k ∧ #S = n ∧ #(edges G S) = m

lemma deg_image (G : SimpleGraph V) {f : U → V} (i : Function.Injective f)
    (P : Finset U) (a : U) :
    deg (G.comap f) P a = deg G (P.image f) (f a) := by
  have q : (near (G.comap f) P a).image f = near G (P.image f) (f a) := by
    ext y
    constructor
    · intro b
      obtain ⟨x,t,rfl⟩ := mem_image.mp b
      obtain ⟨j,v⟩ := mem_near.mp t
      exact mem_near.mpr ⟨mem_image_of_mem f j,v⟩
    intro b
    obtain ⟨j,v⟩ := mem_near.mp b
    obtain ⟨x,t,rfl⟩ := mem_image.mp j
    exact mem_image.mpr ⟨x,mem_near.mpr ⟨t,v⟩,rfl⟩
  rw [deg,deg,←q,card_image_of_injective _ i]

lemma edges_image (G : SimpleGraph V) {f : U → V} (i : Function.Injective f)
    (P : Finset U) :
    #(edges (G.comap f) P) = #(edges G (P.image f)) := by
  have a := handshake G (P.image f)
  rw [sum_image i.injOn] at a
  simp_rw [←deg_image G i] at a
  rw [handshake] at a
  omega

lemma avoid_image (g : Avoids G S k) {f : U → V} (i : Function.Injective f)
    (v : P.image f ⊆ S) : Avoids (G.comap f) P k := by
  intro A j t h
  apply g ((image_mono f j).trans v) ((card_image_of_injective _ i).trans t)
  intro y b
  obtain ⟨x,l,rfl⟩ := mem_image.mp b
  rw [←deg_image G i]
  exact h _ l

theorem realize (w : Witness k n m) :
    ∃ G : SimpleGraph (Fin n), Avoids G univ k ∧ #(edges G univ) = m := by
  obtain ⟨V,G,S,h,u,t⟩ := w
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = n by simpa using u)).symm
  let f (i : Fin n) : V := e i
  have i : Function.Injective f := Subtype.val_injective.comp e.injective
  have v : univ.image f = S := by
    ext y
    constructor
    · intro b
      obtain ⟨x,_,rfl⟩ := mem_image.mp b
      exact (e x).property
    intro j
    exact mem_image.mpr ⟨e.symm ⟨y,j⟩,mem_univ _,by simp [f]⟩
  refine ⟨G.comap f,avoid_image h i v.subset,?_⟩
  rw [edges_image G i,v,t]

theorem minimal (w : Witness k n m)
    (b : ∀ G : SimpleGraph (Fin n), Avoids G univ k → #(edges G univ) ≤ m) :
    IsLeast (Orders n k) (n.choose 2 - m) := by
  obtain ⟨G,h,t⟩ := realize w
  have := capacity G univ
  rw [card_univ,Fintype.card_fin] at this
  refine ⟨orders_iff.mpr ⟨G,h,by omega⟩,?_⟩
  intro x i
  obtain ⟨F,l,a⟩ := orders_iff.mp i
  have := b _ l
  omega

#print axioms deg_image
#print axioms edges_image
#print axioms avoid_image
#print axioms realize
#print axioms minimal
end Bounds614.Assembly
