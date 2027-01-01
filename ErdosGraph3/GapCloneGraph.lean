import ErdosGraph3.GapCloneBlue

/-!
# The enlarged graph for a one-step Ramsey gap

Use copies of the neighbourhoods of an old red clique.
Separate the copies into two internally red classes and
join an additional red clique to the original vertices
by a matching. Between new classes of different kinds
use the complement of a matching.
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

abbrev Host (V : Type) (k : ℕ) := (V ⊕ Fin k) ⊕ Fin k

def expand (G : SimpleGraph V) (z : Fin k ↪ V) : SimpleGraph (Host V k) where
  Adj a b := match a,b with
    | .inl (.inl x), .inl (.inl y) => G.Adj x y
    | .inl (.inl x), .inl (.inr i) => G.Adj x (z i)
    | .inl (.inr i), .inl (.inl x) => G.Adj x (z i)
    | .inl (.inr i), .inl (.inr j) => i ≠ j ∧ part i = part j
    | .inl (.inl x), .inr i => x = z i
    | .inr i, .inl (.inl x) => x = z i
    | .inl (.inr i), .inr j => i ≠ j
    | .inr j, .inl (.inr i) => i ≠ j
    | .inr i,.inr j => i ≠ j
  symm := ⟨by
    rintro ((x|i)|j) ((y|l)|m) a
    · exact G.adj_symm a
    · exact a
    · exact a
    · exact a
    · exact ⟨a.1.symm,a.2.symm⟩
    · exact a
    · exact a
    · exact a
    exact a.symm⟩
  loopless := ⟨by
    rintro ((x|i)|j)
    · exact G.irrefl
    · exact fun e => e.1 rfl
    exact fun e => e rfl⟩

variable {T : Finset (Host V k)}

lemma length (T : Finset (Host V k)) :
    #T.toLeft.toLeft + #T.toLeft.toRight + #T.toRight = #T := by
  rw [card_toLeft_add_card_toRight,card_toLeft_add_card_toRight]

lemma old {v : V} (h : v ∈ T.toLeft.toLeft) : Sum.inl (.inl v) ∈ T :=
  mem_toLeft.mp (mem_toLeft.mp h)

lemma copy {i : Fin k} (h : i ∈ T.toLeft.toRight) : Sum.inl (.inr i) ∈ T :=
  mem_toLeft.mp (mem_toRight.mp h)

lemma fresh {i : Fin k} (h : i ∈ T.toRight) : Sum.inr i ∈ T := mem_toRight.mp h

#print axioms length
#print axioms old
#print axioms copy
#print axioms fresh
end RamseyGaps.Clone
