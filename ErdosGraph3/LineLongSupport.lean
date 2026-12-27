import ErdosGraph3.LineLongModel

/-!
# Graph realization of the support bound

For a near pair of edges at least one of the four endpoint
pairs admits an exact walk. The graph may have isolated
vertices or multiple components.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph
namespace Root
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Root G)

def seen (n : ℕ) (x y : V) := if 0 < a.density n x y then (1:ℝ) else 0

theorem seen_sym (n : ℕ) (x y : V) : a.seen n x y = a.seen n y x := by
  unfold seen density
  rw [(a.walk.kernel n).rev x y]

theorem seen_nn (n : ℕ) (x y : V) : 0 ≤ a.seen n x y := by
  unfold seen; split <;> norm_num

theorem seen_one {n : ℕ} {x y : V} {d : ℝ} (cap : ∀ z, deg G z ≤ d)
    (h : via G (n+1) (a.home x) (a.home y)) : a.seen n x y = 1 := by
  have p := a.nz.trans_le (a.walk_bound cap h)
  have b : 0 < a.density n x y := by
    by_contra! bad
    rw [le_antisymm bad (a.density_nonneg _ _ _),mul_zero] at p
    exact (lt_irrefl _) p
  exact if_pos b

theorem seen_bound {n : ℕ} {r d : ℝ} (hr : 0 ≤ r)
    (cap : ∀ z, deg G z ≤ d) (many : d^(n+2) ≤ r*vol G)
    (x y : V) : a.seen n x y ≤ r*a.density n x y := by
  have hd : 0 < d := (a.live x).trans_le (cap _)
  by_cases h : via G (n+1) (a.home x) (a.home y)
  · rw [a.seen_one cap h]
    apply le_of_mul_le_mul_left _ (show 0 < d^(n+2) by positivity)
    rw [mul_one,mul_left_comm]
    exact many.trans (mul_le_mul_of_nonneg_left (a.walk_bound cap h) hr)
  unfold seen
  rw [a.no_walk h,if_neg (lt_irrefl _),mul_zero]

theorem support_long {n : ℕ} {r d : ℝ} (hr : 0 ≤ r)
    (cap : ∀ z, deg G z ≤ d) (many : d^(n+2) ≤ r*vol G)
    (near : ¬ HasFarEdges G (n+2)) :
    Nonempty (Screen a.walk r (a.walk.kernel n)) := by
  refine ⟨⟨a.seen n,?_,a.seen_sym n,a.seen_bound hr cap many,?_,?_⟩⟩
  · intro x y; unfold seen; split <;> simp
  · intro x y h
    change a.density n x y = 0
    unfold seen at h
    split at h
    · norm_num at h
    rename_i e
    exact le_antisymm (not_lt.mp e) (a.density_nonneg _ _ _)
  intro x u y v e f
  have hx := a.trans_adj (x := x) (y := u) e
  have hy := a.trans_adj (x := y) (y := v) f
  have i := a.seen_nn n x y
  have j := a.seen_nn n x v
  have k := a.seen_nn n u y
  have l := a.seen_nn n u v
  rcases via_edges (k := n+1) near hx hy with h|h|h|h
  · rw [a.seen_one cap h]; linarith only [j,k,l]
  · rw [a.seen_one cap h]; linarith only [i,k,l]
  · rw [a.seen_one cap h]; linarith only [i,j,l]
  rw [a.seen_one cap h]; linarith only [i,j,k]

end Root

#print axioms Root.seen_bound
#print axioms Root.support_long
end Bounds934
