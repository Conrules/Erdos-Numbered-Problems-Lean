import ErdosGraph3.BurrTailEither

/-!
# Sharp comparison with one vertex joined to two roots

For n ≥ 128 the two-neighbour extension can be
followed by up to n−3 further vertices, each with
at most one earlier neighbour. Separate components
with a low degeneracy can also be added.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


open Bounds87

variable [Fintype V]

theorem paired [Fintype Z] (g : Handle G A B) (h : Handle H L M)
    (u : #A = n) (v : #L = n) (p : 128 ≤ n)
    (s : A ∪ B = univ) (t : L ∪ M = univ) : graphRamsey G H ≤ RamseyGaps.diag n := by
  have y := (reserve_room (n+n) u.le (by have := g.small;omega : #B < #A)).trans (reserve_le p)
  have r : 0 < RamseyGaps.diag n := by omega
  let w : Nonempty (Fin (RamseyGaps.diag n)) := ⟨⟨0,r⟩⟩
  apply hit_upper
  intro C
  rcases either (S := univ) g h u v p (by simp) C with a|a
  · rw [s] at a; exact Or.inl a.copy
  rw [t] at a; exact Or.inr a.copy

theorem exact_clique (g : Handle G A B) (c : G.IsNClique n A)
    (p : 128 ≤ n) (s : A ∪ B = univ) : diagonalGraphRamsey G = RamseyGaps.diag n :=
  Nat.le_antisymm (paired g g c.card_eq c.card_eq p s s)
    (clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum))

theorem separate (p : 128 ≤ n) (w : #A = n) (g : Handle G A B)
    (i : Sparse.Separate G (A ∪ B)) (f : Bounds567.Degenerate G (A ∪ B)ᶜ d)
    (z : Fintype.card V < 2^k) (h : 2*Sparse.cost k k d ≤ n) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  have y := Sparse.pay p (show Fintype.card V + 1 ≤ 2^k from z) h
  have a : #(A ∪ B) ≤ 2*n := (card_union_le _ _).trans (by have := g.small; omega)
  have r : 0 < RamseyGaps.diag n := by omega
  let s : Nonempty (Fin (RamseyGaps.diag n)) := ⟨⟨0,r⟩⟩
  apply hit_upper
  intro C
  let S : Finset (Fin (RamseyGaps.diag n)) := univ
  have b : #S = RamseyGaps.diag n := by simp [S]
  have u : Sparse.price (Fintype.card V) d k + #(A ∪ B) ≤ #S := by omega
  by_contra t
  have e : Safe G C := not_or.mp t
  rcases either g g w w p b.ge C with l|l
  · exact e.1 (Sparse.finish i f e.2 z u l)
  exact e.2 (Sparse.finish i f e.flip.2 z u l)

#print axioms paired
#print axioms exact_clique
#print axioms separate
end Bounds545.Bridge
