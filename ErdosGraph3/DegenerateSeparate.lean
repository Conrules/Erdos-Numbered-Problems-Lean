import ErdosGraph3.DegenerateSmall
import ErdosGraph3.RootedJoin

/-!
# Embedding a separate graph in the remaining vertices

A partial copy of P needs exactly |P| vertices of the host.
If its complement in the pattern has low degeneracy and
there are no edges between the two parts, place the rest
in the same colour or obtain a full opposite copy.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


def Separate (G : SimpleGraph V) (P : Finset V) :=
  ∀ x ∈ P, ∀ y ∉ P, ¬G.Adj x y

variable [Fintype V]

theorem finish (i : Separate G P) (f : Degenerate G Pᶜ d)
    (v : G.Free Cᶜ) (z : Fintype.card V < 2^s)
    (u : price (Fintype.card V) d s + #P ≤ #S) (l : Lands G P C S) :
    G ⊑ C := by
  obtain ⟨e,h⟩ := l
  let X := P.image e
  have j : X ⊆ S := by
    intro y b
    obtain ⟨x,a,rfl⟩ := mem_image.mp b
    exact h.maps _ a
  have q : Places G P C X e := ⟨fun x a => mem_image_of_mem _ a,h.inj,h.edges⟩
  have c : price (Fintype.card V) d s ≤ #(S \ X) := by
    have y : #X ≤ #P := card_image_le
    have := card_sdiff_add_card_eq_card j
    omega
  obtain ⟨r,t⟩ := force f (card_le_univ _) (limited v le_rfl _) z c
  have a := q.join t disjoint_compl_right sdiff_disjoint.symm j sdiff_subset
    (fun x b y m g => (i x b y (mem_compl.mp m) g).elim)
  rw [union_compl] at a
  exact a.copy

#print axioms finish
end Bounds545.Sparse
