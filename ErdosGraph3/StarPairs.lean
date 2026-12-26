import ErdosGraph3.StarMatrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# A second-moment count on subsets

No two distinct vertices have two common neighbours. Count the
ordered pairs from S seen at each vertex. Two consequences will
be used separately, once for a small local set and once to control
the number of vertices with many unpaired neighbours.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {x y : V}

def hit (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  ∑ y ∈ S, M G x y

theorem hit_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    hit G S x = (#(S ∩ G.neighborFinset x) : ℝ) := by
  have e : S.filter (G.Adj x) = S ∩ G.neighborFinset x := by ext; simp
  simp only [hit,M,adjMatrix_apply,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype V] in
theorem hit_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, hit G T x = ∑ y ∈ T, hit G S y := by
  unfold hit
  rw [Finset.sum_comm (f := fun x y => M G x y)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp [M,G.adj_comm x y]

theorem Near.hits (h : Near G m r) (S : Finset V) :
    ∑ y, hit G S y = (#S : ℝ)*(m+1) := by
  rw [hit_comm]
  simp [hit_card,h.red]
  ring

theorem Thin.pairs (h : Thin G) (S T : Finset V) :
    ∑ y ∈ T, hit G S y * (hit G S y-1) ≤ (#S : ℝ)*((#S : ℝ)-1) := by
  have same (z : V) : hit G S z * (hit G S z-1) =
      ∑ x ∈ S, ∑ y ∈ S.erase x, M G x z * M G z y := by
    calc
      _ = ∑ x ∈ S, M G z x * (hit G S z-1) := by
        rw [← sum_mul]; rfl
      _ = _ := by
        refine sum_congr rfl fun x hx => ?_
        rw [← mul_sum]
        by_cases a : G.Adj x z
        · have p := sum_erase_add (s := S) (fun y => M G z y) hx
          have w : M G z x = 1 := by simp [M,a.symm]
          have t : M G x z = 1 := by simp [M,a]
          rw [w] at p
          rw [w,t,one_mul,one_mul,hit,← p]
          ring
        · simp [M,a,show ¬ G.Adj z x from fun q => a q.symm]
  have one (x y : V) (n : x ≠ y) : ∑ z ∈ T, M G x z * M G z y ≤ 1 := by
    calc
      _ ≤ ∑ z, M G x z * M G z y := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
        intro z _ _
        simp only [M,adjMatrix_apply]
        split_ifs <;> norm_num
      _ = (M G * M G) x y := rfl
      _ ≤ 1 := by
        have a : 0 ≤ M (gap G) x y := by simp only [M,adjMatrix_apply]; split <;> norm_num
        linarith only [h.common n,a]
  simp_rw [same]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm]
  have g := sum_le_sum (s := S.erase x) (fun y hy => one x y (mem_erase.mp hy).1.symm)
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hx,
    Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one] at g
  exact g

theorem Near.hit_square (h : Near G m r) (S : Finset V) :
    ∑ y, hit G S y ^ 2 ≤ (#S : ℝ)*((#S : ℝ)+m) := by
  have a := h.thin.pairs S univ
  simp only [mul_sub,mul_one,sum_sub_distrib,h.hits] at a
  simp only [pow_two]
  linarith only [a]

#print axioms Thin.pairs
#print axioms Near.hit_square
end Bounds552
