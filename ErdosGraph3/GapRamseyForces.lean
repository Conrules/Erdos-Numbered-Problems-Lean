import ErdosGraph3.GapRamseyBinomial

/-!
# Threshold and witnesses

The binomial bound ensures that the least forcing order
is attained. Every smaller order admits a colouring that
avoids the two specified clique sizes.
-/

noncomputable section
namespace RamseyGaps
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

def Forces (m n N : ℕ) := ∀ G : SimpleGraph (Fin N), ¬ Avoid G univ m n

lemma threshold (m n : ℕ) : R (m+1) (n+1) = sInf {N | Forces m n N} := by
  unfold R
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq,Forces,Avoid,limited_iff,
    ←not_cliqueFree_iff_top_isContained,not_and_or]

theorem forces_binomial (m n : ℕ) : Forces m n ((m+n).choose m) := by
  intro G g
  have h := g.binomial
  simp at h

lemma universal (m n : ℕ) : Forces m n (R (m+1) (n+1)) := by
  rw [threshold]
  exact Nat.sInf_mem (show Set.Nonempty {N | Forces m n N} from ⟨_,forces_binomial m n⟩)

lemma Forces.upper (g : Forces m n N) : R (m+1) (n+1) ≤ N := by
  rw [threshold]
  exact Nat.sInf_le (show N ∈ {d | Forces m n d} from g)

lemma witness (h : N < R (m+1) (n+1)) : ∃ G : SimpleGraph (Fin N), Avoid G univ m n := by
  by_contra! g
  exact h.not_ge (Forces.upper g)

lemma R_choose (m n : ℕ) : R (m+1) (n+1) ≤ (m+n).choose m :=
  (forces_binomial m n).upper
#print axioms threshold
#print axioms universal
#print axioms witness
#print axioms R_choose
end RamseyGaps
