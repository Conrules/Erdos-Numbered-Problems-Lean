import ErdosGraph3.ShadowOneAdd

/-!
# Deleting one of the two old points

At each step remove one of the two old points from
the new edge. It now meets even the union of all
previous untrimmed edges at most once.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

lemma single (p : #g = r) (q : y ∈ g) :
    Shrink {g} r 1 (fun e => e.erase y) where
  sub _ _ := erase_subset _ _
  size e i := by
    rw [mem_singleton] at i
    subst e
    exact (card_erase_of_mem q).trans (congrArg (· - 1) p)
  small e f i j d := (d ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)).elim

lemma insert_shrink (s : Shrink S r 1 T) (p : #g = r) (n : g ∉ S)
    (q : #(points S ∩ g) = 2) : ∃ J, Shrink (insert g S) r 1 J := by
  obtain ⟨y,m⟩ := card_pos.mp (by omega : 0 < #(points S ∩ g))
  have u := (mem_inter.mp m).2
  have i : Disjoint S {g} := by simp [n]
  rw [show insert g S = S ∪ {g} by ext; simp]
  refine glue s (single p u) i ?_
  intro e t f b
  rw [mem_singleton] at b
  subst f
  have y1 : T e ∩ g.erase y ⊆ (points S ∩ g).erase y := by
    intro z w
    obtain ⟨a,c⟩ := mem_inter.mp w
    obtain ⟨d,k⟩ := mem_erase.mp c
    exact mem_erase.mpr ⟨d,mem_inter.mpr ⟨in_union t (s.sub t a),k⟩⟩
  exact (card_le_card y1).trans (by rw [card_erase_of_mem m,q])

lemma grow (a : Sparse H h k) (b : Barrier H h k x B) (w : Window H B S h k x)
    (z : ∃ T, Shrink S (h+2) 1 T) (p : g ∈ H) (n : g ∉ S) (u : 2 ≤ #(points S ∩ g)) :
    Window H B (insert g S) h k x ∧ ∃ T, Shrink (insert g S) (h+2) 1 T := by
  obtain ⟨T,s⟩ := z
  obtain ⟨t,j⟩ := w.add a b p n u
  exact ⟨t,insert_shrink s (a.shape.size p) n j⟩

#print axioms single
#print axioms insert_shrink
#print axioms grow
end Bounds1178.Single
