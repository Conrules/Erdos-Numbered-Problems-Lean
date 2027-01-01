import ErdosGraph3.ColexBase

/-!
# Extending an embedding across a cut

Choose the injection on the first part with its attachment
vertices in Q. The second part goes into a disjoint clique
joined to Q. No clique assumption on the pattern is needed.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

theorem Shape.embed [Fintype V] (g : Shape G n r f)
    (s : n ≤ #S) (b : f ≤ #B) (u : Q ⊆ S) (a : r ≤ #Q) (d : Disjoint S B)
    (l : C.IsClique (S : Set W)) (m : C.IsClique (B : Set W))
    (t : ∀ v ∈ Q, ∀ w ∈ B, C.Adj v w) : G ⊑ C := by
  obtain ⟨A,P,i,j,k,h,e⟩ := g
  obtain ⟨c,v⟩ := place (j.trans s) i u (k.trans a)
  obtain ⟨o⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(univ \ A) ≤ Fintype.card B by simpa only [Fintype.card_coe] using h.trans b)
  let y (x : V) (z : x ∉ A) : ↥(univ \ A) := ⟨x,mem_sdiff.mpr ⟨mem_univ _,z⟩⟩
  let φ (x : V) : W := if z : x ∈ A then c ⟨x,z⟩ else o (y x z)
  have left (x : V) (z : x ∈ A) : φ x ∈ S := by
    rw [show φ x = (c ⟨x,z⟩).val from dif_pos z]
    exact (c ⟨x,z⟩).property
  have right (x : V) (z : x ∉ A) : φ x ∈ B := by
    rw [show φ x = (o (y x z)).val from dif_neg z]
    exact (o (y x z)).property
  have inj : Function.Injective φ := by
    intro x w r
    by_cases p : x ∈ A <;> by_cases q : w ∈ A
    · simp only [φ,dif_pos p,dif_pos q] at r
      exact congrArg (fun z : A => z.val) (c.injective (Subtype.ext r))
    · exact (disjoint_left.mp d (left x p) (r.symm ▸ right w q)).elim
    · exact (disjoint_left.mp d (left w q) (r ▸ right x p)).elim
    simp only [φ,dif_neg p,dif_neg q] at r
    exact congrArg (fun z : ↥(univ \ A) => z.val) (o.injective (Subtype.ext r))
  have cross (x w : V) (p : x ∈ A) (q : w ∉ A) (e' : G.Adj x w) :
      C.Adj (φ x) (φ w) := by
    apply t _ _ _ (right w q)
    rw [show φ x = (c ⟨x,p⟩).val from dif_pos p]
    exact v ⟨x,p⟩ (e x p w q e')
  refine ⟨⟨⟨φ,?_⟩,inj⟩⟩
  intro x w z
  by_cases p : x ∈ A <;> by_cases q : w ∈ A
  · exact l (left x p) (left w q) (inj.ne z.ne)
  · exact cross x w p q z
  · exact (cross w x q p z.symm).symm
  exact m (right x p) (right w q) (inj.ne z.ne)

#print axioms Shape.embed
end Bounds545
