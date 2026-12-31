import ErdosGraph3.ShadowAngleBase

/-!
# Subfamilies of an exact extension sequence

Start with two distinct edges and add one edge at a
time meeting the preceding union in exactly two places.
Every subfamily on at least two edges then spans at
least h times its number of edges plus three vertices.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def Loose (S : Finset (Finset V)) (h : ℕ) :=
  ∀ ⦃F : Finset (Finset V)⦄, F ⊆ S → 2 ≤ #F → #F*h+3 ≤ #(points F)

lemma pair_bound (l : Linear H h) (u : F ⊆ H) (p : #F = 2) :
    #F*h+3 ≤ #(points F) := by
  rw [p]
  obtain ⟨e,f,d,rfl⟩ := card_eq_two.mp p
  have a : e ∈ H := u (mem_insert_self _ _)
  have b : f ∈ H := u (by simp)
  have y : 2*h+3 ≤ #(e ∪ f) := by
    by_contra! w
    exact d (l a b (by omega))
  simpa [points] using y

lemma loose_small (l : Linear H h) (u : S ⊆ H) (p : #S ≤ 2) : Loose S h := by
  intro F m g
  exact pair_bound l (m.trans u) (le_antisymm ((card_le_card m).trans p) g)

lemma Loose.add (w : Loose S h) (a : Shape H h) (l : Linear H h)
    (i : S ⊆ H) (j : g ∈ H) (t : #(points S ∩ g) ≤ 2) :
    Loose (insert g S) h := by
  intro F m p
  by_cases s : #F = 2
  · exact pair_bound l (m.trans (insert_subset j i)) s
  by_cases z : g ∈ F
  · have r : F.erase g ⊆ S := by
      intro e q
      obtain ⟨d,b⟩ := mem_erase.mp q
      exact (mem_insert.mp (m b)).resolve_left d
    have c := card_erase_add_one z
    have v := w r (by omega)
    have y := (card_le_card (inter_subset_inter (more r) (Subset.refl g))).trans t
    have b := card_union_add_card_inter (points (F.erase g)) g
    rw [a.size j,← extend,insert_erase z] at b
    rw [← c,Nat.add_mul,one_mul]
    omega
  · exact w (fun e q => (mem_insert.mp (m q)).resolve_left (fun d => z (d ▸ q))) p

lemma two_meet (p : x ∈ D) (q : y ∈ D) (m : x ∈ g) (n : y ∈ g)
    (d : x ≠ y) (w : #(D ∩ g) ≤ 2) : D ∩ g = {x,y} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨p,m⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨q,n⟩))) ?_
  rwa [card_pair d]

#print axioms pair_bound
#print axioms loose_small
#print axioms Loose.add
#print axioms two_meet
end Bounds1178.Angles
