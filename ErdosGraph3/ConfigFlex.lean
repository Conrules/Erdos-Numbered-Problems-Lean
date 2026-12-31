import ErdosGraph3.ConfigMaximum

/-!
# Families realizing every small size

Let h = r−1. We use families in which, for every
j up to their size, some j edges span at most hj+1
vertices. A new edge meeting the union preserves this
property. When the whole family spans at most h times
its size, even a disjoint new edge can be added.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma spread (a : Uniform H r) : #(ground H) ≤ r * #H := by
  have i : #(ground H) ≤ ∑ e ∈ H, #e := card_biUnion_le
  rw [sum_congr rfl (g := fun _ => r) (fun _ m => a m)] at i
  simpa [mul_comm] using i

theorem many_vertices (p : r*s ≤ v) (q : v ≤ n) (t : 0 < s) :
    ex n r v s = min (n.choose r) (s-1) := by
  refine le_antisymm (le_min (ceiling ..) (ex_le q ?_)) (few _ _ _ t)
  intro H a b
  by_contra! j
  obtain ⟨E,i,u⟩ := exists_subset_card_eq (show s ≤ #H by omega)
  have y := spread (a.sub i)
  rw [u] at y
  exact (b i u).not_ge (y.trans p)

def Flex (h : ℕ) (S : Finset (Finset V)) : Prop :=
  ∀ j ≤ #S, ∃ F ⊆ S, #F = j ∧ #(ground F) ≤ h*j+1

lemma Flex.single (p : #e = h+1) : Flex h {e} := by
  intro j i
  rw [card_singleton] at i
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact ⟨∅,empty_subset _,rfl,by simp [ground]⟩
  · exact ⟨{e},Subset.refl _,card_singleton _,by simp [ground,p]⟩

lemma Flex.full (w : Flex h S) : #(ground S) ≤ h * #S + 1 := by
  obtain ⟨F,b,t,y⟩ := w #S le_rfl
  rwa [eq_of_subset_of_card_le b t.ge] at y

lemma Flex.add (w : Flex h S) (n : e ∉ S) (i : #(ground S ∪ e) ≤ h*(#S+1)+1) :
    Flex h (insert e S) := by
  intro j p
  rw [card_insert_of_notMem n] at p
  by_cases q : j ≤ #S
  · obtain ⟨F,b,t,y⟩ := w j q
    exact ⟨F,b.trans (subset_insert _ _),t,y⟩
  rw [show j = #S+1 by omega]
  exact ⟨_,Subset.refl _,card_insert_of_notMem n,by rwa [ground_insert]⟩

lemma Flex.attach (w : Flex h S) (n : e ∉ S) (i : #e = h+1)
    (t : (ground S ∩ e).Nonempty ∨ #(ground S) ≤ h * #S) : Flex h (insert e S) := by
  have y := card_union_add_card_inter (ground S) e
  have q := w.full
  apply w.add n
  rw [Nat.mul_add,mul_one]
  rcases t with a|a
  · have := card_pos.mpr a
    omega
  · omega

#print axioms spread
#print axioms many_vertices
#print axioms Flex.single
#print axioms Flex.full
#print axioms Flex.attach
end Bounds1157
