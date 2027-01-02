import ErdosGraph3.StarCubicPetersen

/-!
# A third-trace bound that tracks the unpaired degrees

Summing the two-by-two crossing estimate over all oriented
defect edges leaves a coefficient of five on the first trace.
This applies whether or not the red degree is even.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G m 3)

include h

lemma cross (e : (gap G).Adj x y) :
    (M (gap G) * (M G * M (gap G))) x y ≤
      3 + (#(unpaired G x):ℝ) + (#(unpaired G y):ℝ) - M G x y := by
  let S := (gap G).neighborFinset x
  let T := (gap G).neighborFinset y
  have i : y ∈ S := ((gap G).mem_neighborFinset _ _).mpr e
  have j : x ∈ T := ((gap G).mem_neighborFinset _ _).mpr e.symm
  have r : #(S.erase y) = 2 := by
    rw [card_erase_of_mem i,show #S = 3 from (card_neighborFinset_eq_degree ..).trans
      (h.missing _)]
  have s : #(T.erase x) = 2 := by
    rw [card_erase_of_mem j,show #T = 3 from (card_neighborFinset_eq_degree ..).trans
      (h.missing _)]
  rw [center]
  change ∑ z ∈ S, hit G T z ≤ _
  rw [← sum_erase_add S _ i,hit_comm,← sum_erase_add T _ j]
  have f : hit G (S.erase y) x + M G x y = (#(unpaired G x):ℝ) := by
    rw [hit, sum_erase_add S (fun z => M G x z) i,← hit,hit_card,inter_comm]
    rfl
  have g : hit G T y = (#(unpaired G y):ℝ) := by
    rw [hit_card,inter_comm]
    rfl
  linarith only [f,g,three h.thin r s]

theorem third_cap : third G ≤ 9*(Fintype.card V:ℝ)+5*first G := by
  let t := fun x => (#(unpaired G x):ℝ)
  have f (x : V) :
      ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x ≤
        (9+2*t x) + ∑ y ∈ (gap G).neighborFinset x, t y := by
    rw [show ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x =
      ∑ y ∈ (gap G).neighborFinset x, (M (gap G) * (M G * M (gap G))) x y from
        (gap G).mul_adjMatrix_apply _ _ _]
    apply (sum_le_sum fun y i => cross h
      (((gap G).mem_neighborFinset x y).mp i)).trans
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,
      h.missing,← hit,hit_card,inter_comm,Nat.cast_ofNat]
    unfold t unpaired
    linarith
  have w : (∑ x, ∑ y ∈ (gap G).neighborFinset x, t y) = 3*∑ x, t x := by
    have q (x : V) : ∑ y ∈ (gap G).neighborFinset x, t y =
        ∑ y, if (gap G).Adj y x then t y else 0 := by
      rw [← sum_filter]
      exact sum_congr (by ext y; simp [(gap G).adj_comm y x]) fun y _ => rfl
    simp_rw [q]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,
      show univ.filter ((gap G).Adj x) = (gap G).neighborFinset x by ext; simp,
      card_neighborFinset_eq_degree,h.missing,Nat.cast_ofNat]
  rw [third,← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,trace,first_eq]
  simp only [diag_apply]
  have b := sum_le_sum (s := univ) (fun x _ => f x)
  rw [sum_add_distrib,w,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at b
  unfold t at b
  linarith only [b]

end EvenDegree
#print axioms EvenDegree.cross
#print axioms EvenDegree.third_cap
end Bounds552.Cubic
