import ErdosGraph3.ChromaRamseyImages
import ErdosGraph3.ChromaRamseyEdges
import ErdosGraph3.ChromaRamseyClique

/-!
# A density lower bound for every induced subgraph

On the natural logarithm scale the first moment costs just
log 2 divided by the order of the chosen subgraph. This
form will let us use either a dense core or a large clique.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

def mass (G : SimpleGraph V) (S : Finset V) := #(G.induce (S : Set V)).edgeFinset

lemma log_bound (p : 0 < Fintype.card V) (G : SimpleGraph V) :
    (#G.edgeFinset:ℝ)*log 2 ≤ Fintype.card V * log (diagonalGraphRamsey G) + log 2 := by
  have t : (2:ℝ)^#G.edgeFinset ≤
      (diagonalGraphRamsey G:ℝ)^Fintype.card V * 2 := by exact_mod_cast count G
  have q : 0 < (diagonalGraphRamsey G:ℝ) := Nat.cast_pos.mpr (p.trans_le (order G))
  have u := log_le_log (by positivity) t
  rwa [log_mul (by positivity) (by norm_num),log_pow,log_pow] at u

lemma log_set (h : 0 < #S) (G : SimpleGraph V) :
    (mass G S:ℝ) * log 2 ≤ #S * log (diagonalGraphRamsey G) + log 2 := by
  have p : 0 < Fintype.card (S : Set V) := by simpa using h
  have g : G.induce (S : Set V) ⊑ G := ⟨Copy.induce _ _⟩
  have t := log_le_log (Nat.cast_pos.mpr (p.trans_le (order _))) (Nat.cast_le.mpr (mono g))
  have u := log_bound p (G.induce (S : Set V))
  have r := u.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (Fintype.card (S : Set V)))) _)
  simpa [mass] using! r

lemma log_clique (p : 0 < G.cliqueNum) (t : 0 < k) (h : k ≤ G.cliqueNum + d) :
    log (diag k) ≤ log (diagonalGraphRamsey G) + d * log (576/23) := by
  have u : 0 < (diag k:ℝ) := Nat.cast_pos.mpr (t.trans_le (Spencer.trivial_size t))
  have l := log_le_log (by positivity) (price p h)
  rw [log_mul (by positivity) u.ne',log_pow,log_div (by norm_num) (by norm_num)] at l
  rw [log_div (by norm_num) (by norm_num)]
  linarith

#print axioms log_bound
#print axioms log_set
#print axioms log_clique
end Bounds87
