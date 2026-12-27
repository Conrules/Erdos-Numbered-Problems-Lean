import ErdosGraph3.LineGraph

/-!
# From small edge distance to a walk of the desired length

After taking a shortest walk between endpoints, prepend a copy
of the first edge at each extra step. The initial endpoint
alternates, so both parities are covered.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x u y v : V}

def via (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ z, G.Adj x z ∧ via G k z y

theorem via_one : via G 1 x y ↔ G.Adj x y := by
  simp [via]

theorem via_walk (w : G.Walk x y) : via G w.length x y := by
  induction w with
  | nil => exact rfl
  | cons e _ ih => exact ⟨_,e,ih⟩

theorem via_pad {n k : ℕ} (e : G.Adj x u) (w : via G n x y) (le : n ≤ k) :
    via G k x y ∨ via G k u y := by
  induction k, le using Nat.le_induction with
  | base => exact Or.inl w
  | succ k _ ih =>
    rcases ih with a|a
    · exact Or.inr ⟨x,e.symm,a⟩
    exact Or.inl ⟨u,e,a⟩

theorem via_close {k : ℕ} (e : G.Adj x u)
    (h : G.edist x y < ((k+1 : ℕ) : ℕ∞)) :
    via G k x y ∨ via G k u y := by
  have n : G.edist x y ≠ ⊤ := ne_of_lt (h.trans_le le_top)
  obtain ⟨w,hw⟩ := exists_walk_of_edist_ne_top n
  rw [← hw] at h
  have l : w.length < k+1 := by exact_mod_cast h
  exact via_pad e (via_walk w) (Nat.le_of_lt_succ l)

theorem via_edges {k : ℕ} (h : ¬ HasFarEdges G (k+1)) (hx : G.Adj x u) (hy : G.Adj y v) :
    via G k x y ∨ via G k x v ∨ via G k u y ∨ via G k u v := by
  by_contra bad
  apply h
  refine ⟨x,u,y,v,hx,hy,?_⟩
  intro i hi j hj
  by_contra! close
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact bad ((via_close hx close).imp_right fun q => Or.inr (Or.inl q))
  · exact bad (Or.inr ((via_close hx close).imp_right fun q => Or.inr q))
  · rcases via_close hx.symm close with a|a
    · exact bad (Or.inr (Or.inr (Or.inl a)))
    exact bad (Or.inl a)
  rcases via_close hx.symm close with a|a
  · exact bad (Or.inr (Or.inr (Or.inr a)))
  exact bad (Or.inr (Or.inl a))

#print axioms via_walk
#print axioms via_pad
#print axioms via_close
#print axioms via_edges
end Bounds934
