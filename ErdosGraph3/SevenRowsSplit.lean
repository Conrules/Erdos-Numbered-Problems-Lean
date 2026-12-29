import ErdosGraph3.SevenCubeNine
import ErdosGraph3.SixFieldAll

/-!
# The possible bipartitions on seven vertices

Nine edges force a 3 by 4 split, unless a pair has at least
four common neighbours. We retain the actual neighbourhoods
in the data so that subsequent arguments apply to all hosts.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares Bounds766.FieldGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W}
  {A B S T : Finset V} {a b c d u v w x y z : V} {n k l m : ℕ}

def PairCap (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ≠ y → #(joint G x y) ≤ t

structure Rows (G : SimpleGraph V) (B : Finset V) (a b c : V) : Prop where
  four : #B = 4
  sep : Apart a b c
  outside : a ∉ B ∧ b ∉ B ∧ c ∉ B
  inside : ns G a ⊆ B ∧ ns G b ⊆ B ∧ ns G c ⊆ B
  size : D G a + D G b + D G c = G.edgeSet.ncard

lemma bounds_pair (u : ns G a ⊆ B) (v : ns G b ⊆ B) :
    D G a + D G b ≤ #B + #(joint G a b) := by
  unfold D joint
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset u v)) _

lemma split_short (s : PairCap G 3) (p : G.IsBipartiteWith A B)
    (e : 9 ≤ G.edgeSet.ncard) (sz : #A+#B = 7) (small : #A ≤ #B) :
    ∃ a b c, Rows G B a b c := by
  have d : ∑ x ∈ A, D G x = G.edgeSet.ncard := by
    simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges p]
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  have fit : ∀ x ∈ A, ns G x ⊆ B := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset p hx (mem_ns.mp hy)
  have h : 2 ≤ #A := by
    have g := sum_le_sum (s := A) fun x hx => card_le_card (fit x hx)
    rw [sum_const,smul_eq_mul] at g
    unfold D at d
    rw [d] at g
    nlinarith
  have q : #A = 3 := by
    by_contra ne
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (show #A = 2 by omega)
    rw [sum_pair xy] at d
    have b := bounds_pair (fit x (by simp)) (fit y (by simp))
    have t := s xy
    omega
  obtain ⟨x,y,z,f,g,h',rfl⟩ := card_eq_three.mp q
  have avoid : ∀ i ∈ ({x,y,z} : Finset V), i ∉ B := fun _ hi => Set.disjoint_left.mp p.disjoint hi
  refine ⟨x,y,z,by omega,⟨f,g,h'⟩,⟨avoid _ (by simp),avoid _ (by simp),avoid _ (by simp)⟩,
    ⟨fit _ (by simp),fit _ (by simp),fit _ (by simp)⟩,?_⟩
  rw [sum_insert (by simp [f,g]),sum_pair h',← add_assoc] at d
  exact d

theorem rows_of_seven (sz : Fintype.card V = 7) (s : PairCap G 3)
    (p : G.IsBipartite) (e : 9 ≤ G.edgeSet.ncard) : ∃ B a b c, Rows G B a b c := by
  obtain ⟨A,t⟩ := bipartition p
  have h := (card_add_card_compl A).trans sz
  rcases le_total #A #(Aᶜ) with u|u
  · exact ⟨_,split_short s t e h u⟩
  exact ⟨_,split_short s t.symm e ((add_comm ..).trans h) u⟩

#print axioms bounds_pair
#print axioms rows_of_seven
end Bounds766.Seven
