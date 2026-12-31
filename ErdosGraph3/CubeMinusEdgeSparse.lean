import ErdosGraph3.CubeMinusEdgeCore

/-!
# No more edges than vertices in the remaining link

Remove any vertex of degree zero or one. In the remaining
case the degree bound applies on both sides. We keep the
two sets separate so that no identification of the
vertices or of an edge with a directed pair is required.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

lemma Arms.low_left (_h : Arms G x y A B) (ha : a ∈ A)
    (d : #(into G a B) ≤ 1) (r : arcs G (A.erase a) B ≤ #(A.erase a)+#B) :
    arcs G A B ≤ #A+#B := by
  have s := arcs_erase G B ha
  rw [card_erase_of_mem ha] at r
  have := card_pos.mpr ⟨a,ha⟩
  omega

theorem Arms.sparse (h : Arms G x y A B) (no : ¬cutCube ⊑ G) : arcs G A B ≤ #A+#B := by
  induction sz : #A+#B using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    rw [← sz]
    by_cases l : ∀ p ∈ A, 2 ≤ #(into G p B)
    · by_cases r : ∀ p ∈ B, 2 ≤ #(into G p A)
      · have p := arcs_bound (h.two no l r)
        have q := arcs_bound (h.flip.two no r l)
        rw [arcs_flip] at q
        omega
      push Not at r
      obtain ⟨v,hv,z⟩ := r
      rw [arcs_flip,add_comm]
      apply h.flip.low_left hv (by omega)
      rw [arcs_flip,add_comm]
      apply ih _ _ (h.subsets (Subset.refl _) (erase_subset _ _)) rfl
      rw [card_erase_of_mem hv]
      have := card_pos.mpr ⟨v,hv⟩
      omega
    push Not at l
    obtain ⟨u,hu,z⟩ := l
    apply h.low_left hu (by omega)
    apply ih _ _ (h.subsets (erase_subset _ _) (Subset.refl _)) rfl
    rw [card_erase_of_mem hu]
    have := card_pos.mpr ⟨u,hu⟩
    omega

#print axioms Arms.sparse
end Bounds766.EdgeCube
