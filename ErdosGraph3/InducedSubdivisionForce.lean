import ErdosGraph3.InducedSubdivisionRetain

/-!
# One selected internal vertex forces its neighbours

Both neighbours are needed, even if the exterior can use a single bridge
at one of its branch vertices.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

variable (D : Network B E)

lemma neighbor (l : 0 < i) (u : i < D.span e)
    {w : B ⊕ E × ℕ} (h : (graph D).Adj (inr (e,i)) w) :
    w = point D e (i-1) ∨ w = point D e (i+1) := by
  obtain ⟨v,f,j,_,t⟩ := h
  have a : inr (e,i) ∈ arc D f j := by rw [t]; simp
  have b : w ∈ arc D f j := by rw [t]; simp
  obtain ⟨rfl,q⟩ := which_arc D a
  simp only [arc,mem_insert,mem_singleton] at b
  have r := inside D l u
  rcases q with q|q
  · rw [q,r] at b
    exact Or.inr (b.resolve_left v.symm)
  rw [q,r] at b
  rw [show i-1 = j by omega]
  exact Or.inl (b.resolve_right v.symm)

theorem force (h : Supported (graph D) Y (inl z)) (l : 0 < i) (u : i < D.span e)
    (a : point D e i ∈ Y) :
    point D e (i-1) ∈ Y ∧ point D e (i+1) ∈ Y := by
  rw [inside D l u] at a
  have t := h _ a
  simp only [reduceCtorEq,if_false,zero_add] at t
  let W : Finset (B ⊕ E × ℕ) := {point D e (i-1),point D e (i+1)}
  have v : near (graph D) Y (inr (e,i)) ⊆ W := by
    intro w j
    simpa only [W,mem_insert,mem_singleton] using neighbor D l u (mem_near.mp j).2
  have b : #W ≤ 2 := (card_insert_le _ _).trans (by simp)
  have q := eq_of_subset_of_card_le v (b.trans t)
  have y : W ⊆ Y := by rw [←q]; exact filter_subset _ _
  exact ⟨y (by simp [W]),y (by simp [W])⟩

#print axioms neighbor
#print axioms force
end Bounds614.Subdivision
