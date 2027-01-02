import ErdosGraph3.StarCubicPossible

/-!
# Row sums and diagonal entries of the quotient

Work with one representative of each part. A row sums to
twenty and the corresponding diagonal entry of the squared
quotient is the order of the part plus sixteen.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


def pick (i : V) (S : Finset V) : V := if h : S.Nonempty then h.choose else i

omit [DecidableRel G.Adj] in
lemma picked (i : V) {S : Finset V} (u : S ∈ parts G) : cell G (pick i S) = S := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp u
  apply Eq.symm
  apply same
  have w : (cell G j).Nonempty := ⟨j,self G j⟩
  rw [pick,dif_pos w]
  exact w.choose_spec

theorem partition_sum (i : V) (f : V → ℝ)
    (c : ∀ z w, z ∈ cell G w → f z = f w) :
    ∑ S ∈ parts G, (toCell G i (pick i S):ℝ) * f (pick i S) =
      ∑ z, M G i z * f z := by
  rw [← cover G,sum_biUnion (pairwise G)]
  apply sum_congr rfl
  intro S u
  have t : (toCell G i (pick i S):ℝ) = hit G S i := by
    rw [hit_card,toCell,picked i u]
  rw [t,hit,sum_mul]
  refine sum_congr rfl fun z a => ?_
  rw [c z (pick i S) (by rw [picked i u]; exact a)]

variable (h : Near G 19 3)
include h

theorem tot (i : V) :
    ∑ S ∈ parts G, toCell G i (pick i S) = 20 := by
  have w := partition_sum (G := G) i (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at w
  rw [← hit,hit_card,univ_inter,card_neighborFinset_eq_degree,h.red] at w
  exact_mod_cast w

theorem diag (i : V) :
    ∑ S ∈ parts G, toCell G i (pick i S) * toCell G (pick i S) i =
      #(cell G i) + 16 := by
  have w := partition_sum i (hit G (cell G i)) fun _ _ a => hits_same h a _
  rw [row h i i,if_pos (self _ _)] at w
  simp only [hit_card] at w
  norm_num at w
  unfold toCell at *
  exact_mod_cast w
end Lift

#print axioms Lift.partition_sum
#print axioms Lift.tot
#print axioms Lift.diag
end Bounds552.Cubic
