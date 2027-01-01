import ErdosGraph3.ChromaRamseyMono
import Mathlib.Logic.Equiv.Fintype

/-!
# Erdős 545 and graphs with few attachment vertices

The proposed extremizer uses Option (Fin n) as in Formal
Conjectures. A more general graph may have up to f vertices
outside a set of size n. At most r of the n inside vertices
are needed for all edges crossing the cut.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

def knPlusTEdges (n t : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some b => b.val < t
    | some a, none => a.val < t
    | some a, some b => a ≠ b
  symm := ⟨by rintro (_|a) (_|b) <;> simp [ne_comm]⟩
  loopless := ⟨by rintro (_|a) <;> simp⟩

lemma target_lower (n t : ℕ) : diag n ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  rw [←diag_eq]
  exact Bounds87.mono (G := knPlusTEdges n t)
    ⟨⟨⟨Option.some,fun e => e⟩,Option.some_injective _⟩⟩

/-- An order budget and a bound on the inside boundary. -/
def Shape [Fintype V] (G : SimpleGraph V) (n r f : ℕ) :=
  ∃ A P : Finset V, P ⊆ A ∧ #A ≤ n ∧ #P ≤ r ∧ #(univ \ A) ≤ f ∧
    ∀ u ∈ A, ∀ v ∉ A, G.Adj u v → u ∈ P

lemma place (w : #A ≤ #S) (i : P ⊆ A) (j : Q ⊆ S) (z : #P ≤ #Q) :
    ∃ e : A ↪ S, ∀ u : A, u.val ∈ P → (e u).val ∈ Q := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card S by simpa)
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card Q by simpa)
  let a : P ↪ A := ⟨fun u => ⟨u.val,i u.property⟩,fun _ _ e => Subtype.ext (congrArg (fun z : A => z.val) e)⟩
  let b : Q ↪ S := ⟨fun u => ⟨u.val,j u.property⟩,fun _ _ e => Subtype.ext (congrArg (fun z : S => z.val) e)⟩
  obtain ⟨σ,l⟩ := Equiv.Perm.exists_extending_pair (a.trans g) (h.trans b)
    (a.trans g).injective (h.trans b).injective
  refine ⟨g.trans σ.toEmbedding,fun u m => ?_⟩
  have v : σ (g u) = b (h ⟨u.val,m⟩) := l ⟨u.val,m⟩
  change (σ (g u)).val ∈ Q
  rw [v]
  exact (h ⟨u.val,m⟩).property

#print axioms target_lower
#print axioms place
end Bounds545
