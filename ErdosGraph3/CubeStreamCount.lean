import ErdosGraph3.CubeStreamMatch

/-!
# Error plus full-square counts on the collisions

The conclusion uses actual cardinalities on the original cube.
Only squares whose two one-bit insertions have the same ordered
product may contribute to either term.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream
open SimpleGraph Window

variable {n N : ℕ} {H : Graph n} {G : Type*} [Group G] {g : Fin n → G}
  {P : Forecast (Fin n)} {r ε : ℝ} {A B : Event (Fin n)}

def countAt (A : Event (Fin n)) : ℕ := ∑ i, ∑ j, (univ.filter (A i j)).card

theorem count_identity (A : Event (Fin n)) :
    (2 : ℝ)^n * bill (fun i j x => ind (A i j x)) univ = countAt A := by
  have t (i j : Fin n) : (2 : ℝ)^n * (uniform _).E (fun x => ind (A i j x)) =
      ((univ.filter (A i j)).card : ℝ) := by
    rw [scale_mean]
    simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [bill,pairs,mul_sum,t,countAt,Nat.cast_sum]

theorem price_identity (A B : Event (Fin n)) (N : ℕ) :
    (2 : ℝ)^n * bill (price N A B) univ = (N : ℝ)^2 / 2 * (countAt A + (countAt B : ℝ)) := by
  rw [← count_identity A,← count_identity B,← mul_add,mul_left_comm _ ((2 : ℝ)^n)]
  unfold bill pairs price
  simp only [(uniform _).left,(uniform _).add,← mul_sum,sum_add_distrib]

theorem matched_le (g : Fin n → G) (H : Graph n) :
    countAt (matched g (edgeRule H)) ≤ squareCount H :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩

theorem collision_counts (a : CollisionTest univ g P) (hr : 0 < r)
    (m : colors univ (effective g) ≤ r) (hn : 0 < n) (hp : 0 < N)
    (l : 2 * (depthLimit N : ℝ) * (N * r) ≤ n)
    (h : H ≤ cube n) (u : 6 ≤ (N : ℝ)*ε)
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2 : ℝ)^n * (n : ℝ)^2 ≤ 2 * factor N r *
      (countAt (misread g (edgeRule H) P) + (countAt (matched g (edgeRule H)) : ℝ)) := by
  have z : 12*(n : ℝ) ≤ N * (∑ i, bias (edgeRule H) i) := by
    linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (graph_bias hn h b) (Nat.cast_nonneg (α := ℝ) N)]
  have v := (a.controls hp (edge_blind H)).many (effective_partition _ g)
    (price_nn _ _ _) hr m hp (by simpa using l) (by simpa using z)
  rw [card_univ,Fintype.card_fin] at v
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2 : ℝ)^n)).trans_eq ?_
  rw [mul_left_comm _ (4 * (N : ℝ)^2 * depthLimit N * r),price_identity]
  unfold factor
  ring

theorem positive_match (hn : 0 < n)
    (t : (2 : ℝ)^n * (n : ℝ)^2 ≤ 2 * factor N r *
      (countAt A + (countAt (matched g (edgeRule H)) : ℝ)))
    (e : factor N r * countAt A ≤ 2 * (squareCount (cube n) : ℝ)) :
    2 * (squareCount (cube n) : ℝ) < factor N r * countAt (matched g (edgeRule H)) ∧
      cycleGraph 4 ⊑ H := by
  have v : 2 * (squareCount (cube n) : ℝ) < factor N r * countAt (matched g (edgeRule H)) := by
    linarith only [t,e,all_squares n,show 0 < (2 : ℝ)^n*n by positivity]
  refine ⟨v,?_⟩
  by_contra q
  have c := matched_le g H
  rw [squareCount_zero q] at c
  rw [Nat.eq_zero_of_le_zero c,Nat.cast_zero,mul_zero] at v
  exact v.not_ge (by positivity)

end Stream

#print axioms Stream.count_identity
#print axioms Stream.price_identity
#print axioms Stream.collision_counts
#print axioms Stream.positive_match
end Bounds86
