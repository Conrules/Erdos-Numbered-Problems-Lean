import ErdosGraph3.EvenCliqueFlat

/-!
# The number of copies in one fibre

At least half the vertices on the cycle would have to lie
in one fibre. This exceeds the allowed number of copies.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

lemma capacity [NeZero n] {v : Fin n → Vertex P L t} {l : L}
    (w : Injective v) (h : ∀ i, lives R l (v i)) : #(points v)ᶜ ≤ t := by
  have b (i : ↥((points v)ᶜ)) : ∃ j : Fin t, v i.val = .inr (l,j) := by
    have a := h i.val
    have z := mt mem_points.mpr (mem_compl.mp i.property)
    cases e : v i.val with
    | inl _ => rw [e] at z;exact (z trivial).elim
    | inr r =>
      rw [e] at a
      exact ⟨r.2,congrArg Sum.inr (Prod.ext a rfl)⟩
  choose j e using b
  have u : Injective j := by
    intro a b h
    apply Subtype.ext
    apply w
    rw [e a,e b,h]
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective j u

theorem avoids [NeZero k] (h : FlatRange R k) (w : t < k) :
    (cycleGraph (2*k)).Free (host R t) := by
  intro a
  have z := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨v,j,g⟩ := wheel (by omega) a
  have x := card_add_card_compl (points v)
  rw [Fintype.card_fin] at x
  have u := balance g
  obtain ⟨l,m⟩ := one_line g j h (by omega)
  have y := capacity j m
  omega

#print axioms capacity
#print axioms avoids
end Bounds572.Clique
