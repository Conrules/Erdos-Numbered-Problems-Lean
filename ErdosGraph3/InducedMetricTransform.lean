import ErdosGraph3.InducedMetricArms

/-!
# Lifting the lower bound through a star

A circuit passing through the new vertex uses two arms. Replacing the two
by their original edge gives a dense family in the old graph.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

lemma star_mono (h : J ∪ spokes x S ⊆ H ∪ spokes x T)
    (i : x ∉ nodes J) (j : x ∉ nodes H) : J ⊆ H ∧ S ⊆ T := by
  constructor
  · intro e a
    exact (mem_union.mp (h (mem_union_left _ a))).resolve_right
      (fun b => i (in_nodes a (contact b)))
  intro y u
  have b := (mem_union.mp (h (mem_union_right _ (spoke_mem u x)))).resolve_left
    (fun v => j (in_nodes v (mem_insert_self _ _)))
  obtain ⟨z,a,e⟩ := mem_image.mp b
  exact spoke_inj x e ▸ a

lemma pair_union (p : Pairs H) (q : Pairs J) : Pairs (H ∪ J) := by
  intro e i
  exact (mem_union.mp i).elim (p e) (q e)

lemma triangle_edge (c : #T = 3) (i : S ⊆ T) (s : #S = 2) :
    S ∈ triangle T := by
  obtain ⟨y,j,rfl⟩ := opposite c i s
  exact mem_image_of_mem _ j

theorem replace_lower (l : Lower w F k) (p : Pairs F) (a : Balanced w T)
    (c : #T = 3) (t : triangle T ⊆ F) (i : H ⊆ F) (q : Disjoint H (triangle T))
    (b : x ∉ nodes H) (y : x ∉ T) :
    Lower (replace w x T) (H ∪ spokes x T) (2*k) := by
  have v := pair_union (p.sub i) (spoke_pairs y)
  intro R h
  obtain ⟨K,e,d⟩ := h.even.circuit (v.sub h.sub) h.active
  apply le_trans _ (mass_le _ e)
  have u := e.trans h.sub
  have g := d.euler.dense (v.sub u) d.1
  by_cases j : x ∈ nodes K
  · obtain ⟨J,S,rfl,r,s,m⟩ := star_split (v.sub u) x
    have z := m.trans (d.2 x j)
    obtain ⟨w',n⟩ := star_mono u r b
    have f := triangle_edge c n z
    have o : S ∉ J := fun g => Finset.disjoint_left.mp q (w' g) f
    have l' := l.dense p (insert_subset (t f) (w'.trans i)) ((star_dense r s o z).mp g)
    rw [mass,sum_insert o] at l'
    rw [mass_join _ (apart_spokes _ r),replace_old w T r,replace_new _ _ s,arm_pair a c n z]
    unfold mass
    omega
  have r : K ⊆ H := fun _ f => (mem_union.mp (u f)).resolve_right
    (fun z => j (in_nodes f (contact z)))
  rw [replace_old _ _ j]
  exact Nat.mul_le_mul_left _ (l.dense p (r.trans i) g)

#print axioms star_mono
#print axioms pair_union
#print axioms triangle_edge
#print axioms replace_lower
end Bounds614.Metric
