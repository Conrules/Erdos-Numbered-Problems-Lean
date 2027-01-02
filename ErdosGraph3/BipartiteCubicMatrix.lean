import ErdosGraph3.BipartiteMomentNumber
import ErdosGraph3.BalancedCubicUpper

/-!
# Summing the square matrix bound over all colours

Every colour adjacency matrix avoids an all-one three-by-three
submatrix. The two orientations count every edge exactly twice.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds1158 Bounds1158.Matrix
variable {n k : ℕ} {x y a b c : ℝ}

lemma one_graph {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : ¬ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G)
    (p : 12 ≤ x) (q : (n:ℝ) = x^3) :
    ((∑ i, G.degree i : ℕ):ℝ) ≤ Bounds714.Cubic.ceiling x := by
  have b : (#(univ : Finset (Fin n)):ℝ) ≤ x^3 := by simpa using q.le
  simpa only [entries,row,univ_inter,SimpleGraph.card_neighborFinset_eq_degree] using
    Bounds714.Cubic.square (Moment.no_matrix h) p b b

theorem summed (h : ¬ Forces k 3 3 n) (p : 12 ≤ x) (q : (n:ℝ) = x^3) :
    x^6 ≤ (k:ℝ)*Bounds714.Cubic.ceiling x + x^3 := by
  unfold Forces at h
  obtain ⟨C,g⟩ := not_forall.mp h
  have w := sum_le_sum (s := univ) (fun i _ => one_graph (not_exists.mp g i) p q)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Nat.cast_sum] at w
  have b := congrArg (Nat.cast (R:=ℝ)) (Extremal.labels_total C)
  rw [Nat.cast_add,Nat.cast_mul,q] at b
  linarith only [b,w]

#print axioms one_graph
#print axioms summed
end Bounds558.Cubic
