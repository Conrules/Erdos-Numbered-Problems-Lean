import ErdosGraph3.GapRamseySubset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Ramsey numbers of finite graphs

These definitions have the same thresholds as graphRamsey
and diagonalGraphRamsey in Formal Conjectures. The clique
upper bound ensures that the least forcing order is attained.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

def Hits (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) :=
  ∀ C : SimpleGraph (Fin n), G ⊑ C ∨ H ⊑ Cᶜ

def graphRamsey (G : SimpleGraph V) (H : SimpleGraph W) :=
  sInf {n | Hits G H n}

abbrev diagonalGraphRamsey (G : SimpleGraph V) := graphRamsey G G

lemma diag_eq (k : ℕ) :
    diagonalGraphRamsey (completeGraph (Fin k)) = diag k := rfl

lemma complete [Fintype V] (G : SimpleGraph V) (h : Fintype.card V ≤ k) :
    G ⊑ completeGraph (Fin k) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin k) by simpa)
  exact ⟨⟨⟨f,fun e => f.injective.ne e.ne⟩,f.injective⟩⟩

lemma hit_clique (k m : ℕ) :
    Hits (completeGraph (Fin (k+1))) (completeGraph (Fin (m+1))) (R (k+1) (m+1)) := by
  intro C
  have t := universal k m C
  simpa only [Avoid,limited_iff,not_and_or,not_cliqueFree_iff_top_isContained] using t

theorem hits [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Hits G H (graphRamsey G H) := by
  refine Nat.sInf_mem (s := {n | Hits G H n}) ?_
  refine ⟨R (Fintype.card V + 1) (Fintype.card W + 1),fun C => ?_⟩
  exact (hit_clique _ _ C).imp (complete G (Nat.le_succ _)).trans
    (complete H (Nat.le_succ _)).trans

lemma hit_upper (h : Hits G H n) : graphRamsey G H ≤ n :=
  Nat.sInf_le (show n ∈ {i | Hits G H i} from h)

#print axioms diag_eq
#print axioms complete
#print axioms hits
#print axioms hit_upper
end Bounds87
