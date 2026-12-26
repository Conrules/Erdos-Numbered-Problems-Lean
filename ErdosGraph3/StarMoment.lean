import ErdosGraph3.StarTest
import ErdosGraph3.StarCrowd
import ErdosGraph3.StarInside

/-!
# Mixed traces as local graph statistics

In the first trace, count unpaired edges in both directions.
In the second, count the red edges in each defect neighbourhood.
The unpaired neighbours are isolated inside that neighbourhood,
so they can be removed before estimating the second trace.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m r : ℕ}

def rest (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (gap G).neighborFinset x \ unpaired G x

theorem Near.rest_size (h : Near G m r) (x : V) :
    #(rest G x) + #(unpaired G x) = r := by
  have a : unpaired G x ⊆ (gap G).neighborFinset x := inter_subset_right
  rw [rest,card_sdiff_add_card_eq_card a,card_neighborFinset_eq_degree,h.missing]

theorem trim (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    inside G ((gap G).neighborFinset x) = inside G (rest G x) := by
  let S := (gap G).neighborFinset x
  have sub : rest G x ⊆ S := sdiff_subset
  have a (y : V) (ys : y ∈ S) (z : V) (zu : z ∈ unpaired G x) : M G y z = 0 := by
    have b := gap_iff.mp (((gap G).mem_neighborFinset _ _).mp ys)
    simp [M,b.2 z (mem_unpaired.mp zu).1]
  have eq (y : V) (ys : y ∈ S) : hit G (rest G x) y = hit G S y := by
    apply sum_subset sub
    intro z zs nz
    exact a y ys z (Classical.byContradiction fun h => nz (mem_sdiff.mpr ⟨zs,h⟩))
  unfold inside
  symm
  calc
    _ = ∑ y ∈ rest G x, hit G S y := sum_congr rfl fun y hy => eq y (sub hy)
    _ = _ := by
      apply sum_subset sub
      intro y ys ny
      apply sum_eq_zero
      intro z zs
      have p : y ∈ unpaired G x := Classical.byContradiction fun h => ny (mem_sdiff.mpr ⟨ys,h⟩)
      exact (show M G y z = M G z y by simp [M,G.adj_comm y z]).trans (a z zs y p)

theorem first_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    first G = ∑ x, (#(unpaired G x) : ℝ) := by
  rw [first,Matrix.trace]
  exact sum_congr rfl fun x _ => counts (gap G) x x

theorem second_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    second G = ∑ x, inside G (rest G x) := by
  rw [second,← Matrix.mul_assoc,trace_mul_comm,Matrix.trace]
  refine sum_congr rfl fun x _ => ?_
  rw [← trim,diag_apply,M,(gap G).adjMatrix_mul_apply,inside]
  refine sum_congr rfl fun y _ => ?_
  rw [M,(gap G).mul_adjMatrix_apply]
  rfl

theorem second_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ second G := by
  rw [second_eq]
  exact sum_nonneg fun x _ => inside_nonneg G _

theorem first_formula {s b : ℕ} (level : ∀ x, #(unpaired G x) = b ∨ #(unpaired G x) = s)
    (bs : b < s) :
    first G = (Fintype.card V : ℝ)*b + (#(heavy G s) : ℝ)*((s : ℝ)-b) := by
  rw [first_eq]
  have e (x : V) : (#(unpaired G x) : ℝ) =
      (b : ℝ) + if s ≤ #(unpaired G x) then (s : ℝ)-b else 0 := by
    rcases level x with z|z
    · rw [z,if_neg (not_le.mpr bs),add_zero]
    · rw [z,if_pos le_rfl]
      ring
  simp_rw [e]
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,card_univ]
  rfl

#print axioms second_eq
#print axioms first_formula
end Bounds552
