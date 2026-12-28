import ErdosGraph3.CubeStreamPredict

/-!
# Count errors and squares in the original graph

The failure count and square count use the same convention,
one lower vertex for each unordered pair of directions.
The estimate compares the sum of these two counts with the
total number of squares in the complete cube.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

open SimpleGraph Window
variable {n N : ℕ} {H : Graph n} {r ε : ℝ} {P : Forecast (Fin n)}
  {C : Type*} {c : Finset (Fin n) → Fin n → C}

def errors (H : Graph n) (P : Forecast (Fin n)) : ℕ :=
  ∑ i, ∑ j, (univ.filter fun x => i < j ∧ i ∉ x ∧ j ∉ x ∧
    wrong (edgeRule H) i j (P i j) x).card

theorem errors_identity (H : Graph n) (P : Forecast (Fin n)) :
    (2 : ℝ)^n * bill (mistake (edgeRule H) P) univ = errors H P := by
  have t (i j : Fin n) : (2 : ℝ)^n * (uniform _).E (mistake (edgeRule H) P i j) =
      ((univ.filter fun x => i < j ∧ i ∉ x ∧ j ∉ x ∧
        wrong (edgeRule H) i j (P i j) x).card : ℝ) := by
    rw [scale_mean]
    rw [← mul_one (((univ.filter fun x => i < j ∧ i ∉ x ∧ j ∉ x ∧
      wrong (edgeRule H) i j (P i j) x).card : ℝ)),← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro x _
    simp only [mistake,ind]
    split <;> rfl
  simp only [bill,pairs,mul_sum,t,errors,Nat.cast_sum]

def factor (N : ℕ) (r : ℝ) := (N : ℝ)^4 * depthLimit N * r

theorem graph_cost (p : Partition univ c) (a : OnParts univ c P) (hr : 0 < r)
    (m : colors univ c ≤ r) (hn : 0 < n) (hp : 0 < N)
    (l : 2 * (depthLimit N : ℝ) * (N * r) ≤ n)
    (h : H ≤ cube n) (u : 6 ≤ (N : ℝ)*ε)
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2 : ℝ)^n * (n : ℝ)^2 ≤ 2 * factor N r * (errors H P + (squareCount H : ℝ)) := by
  have z : 12*(n : ℝ) ≤ N * (∑ i, bias (edgeRule H) i) := by
    linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (graph_bias hn h b) (Nat.cast_nonneg (α := ℝ) N)]
  have v := a.many p (edge_blind H) hr m hp (by simpa using l) (by simpa using z)
  rw [card_univ,Fintype.card_fin] at v
  rw [← errors_identity H P,← square_identity H,← mul_add,mul_left_comm _ ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (v.trans_eq (by unfold factor; ring)) (by positivity)

theorem counted (hn : 0 < n)
    (t : (2 : ℝ)^n * (n : ℝ)^2 ≤ 2 * factor N r * (errors H P + (squareCount H : ℝ)))
    (e : factor N r * errors H P ≤ 2 * (squareCount (cube n) : ℝ)) :
    2 * (squareCount (cube n) : ℝ) ≤ factor N r * squareCount H ∧ cycleGraph 4 ⊑ H := by
  have v : 2 * (squareCount (cube n) : ℝ) < factor N r * squareCount H := by
    linarith only [t,e,all_squares n,show 0 < (2 : ℝ)^n*n by positivity]
  refine ⟨v.le,?_⟩
  by_contra q
  rw [squareCount_zero q,Nat.cast_zero,mul_zero] at v
  exact v.not_ge (by positivity)

end Stream

#print axioms Stream.errors_identity
#print axioms Stream.graph_cost
#print axioms Stream.counted
end Bounds86
