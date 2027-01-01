import ErdosGraph3.ChromaRamseyMono
import ErdosGraph3.GapTraceRatio

/-!
# Erdős 87. The cost of a clique deficit

Iterating the consecutive Ramsey estimate from problem 812
costs a factor at most 576/23 per missing vertex. Here k
can be any positive target at most the clique number plus d.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

lemma grow (hk : 0 < k) (d : ℕ) :
    23^d * diag (k+d) ≤ 576^d * diag k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,pow_succ,pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ (Trace.diagonal_ratio (k := k+d) (by omega)).le).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm (23^d),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

variable [Fintype V]

lemma nonempty_clique (h : G.chromaticNumber = (k : ℕ∞)) (p : 0 < k) :
    0 < G.cliqueNum := by
  have u : k ≤ Fintype.card V := by
    exact_mod_cast h.symm.le.trans G.chromaticNumber_le_card
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (p.trans_le u)
  change 1 ≤ G.cliqueNum
  simpa using (show G.IsClique (↑({x} : Finset V) : Set V) by simp).card_le_cliqueNum

theorem clique_deficit (p : 0 < G.cliqueNum) (h : k ≤ G.cliqueNum + d) :
    23^d * diag k ≤ 576^d * diagonalGraphRamsey G :=
  (Nat.mul_le_mul_left _ (diag_mono h)).trans ((grow p d).trans
    (Nat.mul_le_mul_left _ (clique_lower le_rfl)))

theorem price (p : 0 < G.cliqueNum) (h : k ≤ G.cliqueNum + d) :
    (23/576:ℝ)^d * diag k ≤ (diagonalGraphRamsey G:ℝ) := by
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (diagonalGraphRamsey G:ℝ)]
  exact_mod_cast clique_deficit p h

#print axioms grow
#print axioms clique_deficit
#print axioms price
end Bounds87
