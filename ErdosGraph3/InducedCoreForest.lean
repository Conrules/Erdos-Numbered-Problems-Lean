import ErdosGraph3.InducedCoreProjection

/-!
# Short cycles in the contraction give supported extensions

A dense nonempty set survives deletion of low degree vertices.
Removing the root from its surviving set gives a forbidden
extension of the original central set.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma floor_size (h : Floor G X 2) (a : X.Nonempty) : 3 ≤ #X := by
  obtain ⟨x,i⟩ := a
  have u := h x i
  have f := deg_add G i
  omega

lemma cycle_set {X : Finset V} (e : X.Nonempty) (b : #X ≤ #(edges G X)) :
    ∃ Y ⊆ X, Y.Nonempty ∧ Floor G Y 2 := by
  by_cases h : Floor G X 2
  · exact ⟨X,Subset.refl _,e,h⟩
  unfold Floor at h
  push Not at h
  obtain ⟨x,i,l⟩ := h
  have j := Bounds667.remove G i
  have q := card_erase_add_one i
  have a : 2 ≤ #X := by
    have v := card_pos.mpr e
    by_contra! g
    have r := capacity G X
    rw [show #X = 1 by omega,show (1:ℕ).choose 2 = 0 by decide] at r
    omega
  obtain ⟨Y,t,u,v⟩ := cycle_set (X:=X.erase x)
    (card_pos.mp (by omega)) (by omega)
  exact ⟨Y,t.trans (erase_subset _ _),u,v⟩
termination_by #X
decreasing_by exact card_erase_lt_of_mem i

theorem Remote.sparse (g : Remote G A B p) (d : Disjoint A B) (v : z ∉ B) :
    Sparse (contract G A z) (insert z B) p := by
  intro X u e b
  by_contra! j
  obtain ⟨Y,h,s,f⟩ := cycle_set e j
  have a := floor_size f s
  have w : Y.erase z ⊆ B := fun _ i =>
    (mem_insert.mp (u (h (mem_erase.mp i).2))).resolve_left (mem_erase.mp i).1
  have r := card_le_card (erase_subset z Y)
  have l := card_le_card h
  have y : Y ⊆ insert z (Y.erase z) := by
    intro x i
    by_cases o : x = z
    · exact mem_insert.mpr (.inl o)
    exact mem_insert_of_mem (mem_erase.mpr ⟨o,i⟩)
  have q := card_le_card y
  have m := card_insert_le z (Y.erase z)
  apply g w (card_pos.mp (by omega)) (by omega)
  intro x i
  have t := (mem_erase.mp i).1
  exact (f x (mem_erase.mp i).2).trans
    ((mono _ y _).trans (contract_le G (d.mono_right w) (fun j => v (w j)) t))

#print axioms cycle_set
#print axioms Remote.sparse
end Bounds614
