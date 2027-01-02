import ErdosGraph3.LocalFlagBudget

/-!
# Graphs obtained from a sequence of incident flags

Join an earlier flag to a later one when the forward
incidence holds and the reverse one fails. Consistency of
an independent set is the ordered condition used above.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

open RamseyGaps

def arc (f g : B.Flag) := B.I f.1.1 g.1.2 ∧ ¬ B.I g.1.1 f.1.2

def host (c : Fin n → B.Flag) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ B.arc (c i) (c j)) ∨ (j < i ∧ B.arc (c j) (c i))
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => e.elim (fun v => lt_irrefl _ v.1) (fun v => lt_irrefl _ v.1)⟩

lemma arc_of_adj {c : Fin n → B.Flag} {i j : Fin n} (a : i < j)
    (e : (B.host c).Adj i j) : B.arc (c i) (c j) :=
  (e.resolve_right fun f => a.not_gt f.1).2

lemma compatible_of_clique {c : Fin n → B.Flag} {T : Finset (Fin n)}
    (i : (B.host c)ᶜ.IsClique (T : Set (Fin n))) : B.compatible c T := by
  intro x a y b w u
  by_contra t
  exact (i a b w.ne).2 (.inl ⟨w,u,t⟩)

theorem independent (w : N ≤ 2^L) (l : 0 < N) (b : N ≤ 2 * Fintype.card X)
    (n₀ : n ≤ N*(L+1)^3) :
    ∃ c : Fin n → B.Flag, Limited (B.host c)ᶜ univ (length q L - 1) := by
  obtain ⟨c,r⟩ := B.choose_flags w l b n₀
  refine ⟨c,?_⟩
  intro T _ i
  by_contra! e
  obtain ⟨A,u,t⟩ := exists_subset_card_eq (show length q L ≤ #T by omega)
  exact r A t (B.compatible_of_clique (fun _ a _ b e => i (u a) (u b) e))

end Board

#print axioms Board.arc_of_adj
#print axioms Board.compatible_of_clique
#print axioms Board.independent
end Bounds667.Flags
