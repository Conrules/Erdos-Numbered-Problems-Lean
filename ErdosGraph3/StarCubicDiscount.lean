import ErdosGraph3.StarCubicUnique

/-!
# A discount on the third trace

If the outer vertex lies in a complete defect component,
each crossing count is at most three. Its total contribution
is at most nine, saving five over the general bound.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

namespace Frame
variable (h : Frame G m)

include h


lemma third_discount : third G + 5*(#(solids G):ℝ) ≤ 14*(Fintype.card V:ℝ) := by
  have g (x : V) :
      ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x +
        (if Solid G x then (5:ℝ) else 0) ≤ 14 := by
    rw [show ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x =
      ∑ y ∈ (gap G).neighborFinset x, (M (gap G) * (M G * M (gap G))) x y from
        (gap G).mul_adjMatrix_apply _ _ _]
    split
    next i =>
      have v (y : V) (j : y ∈ (gap G).neighborFinset x) :
          (M (gap G) * (M G * M (gap G))) x y ≤ 3 := by
        have a := i.extend (block_mem.mpr (.inr (((gap G).mem_neighborFinset _ _).mp j)))
        rw [center]
        have b (u : V) : hit G ((gap G).neighborFinset y) u ≤ 1 := by
          rw [hit_card,Nat.cast_le_one]
          exact a.sparse u
        have r := sum_le_sum (s := (gap G).neighborFinset x) (fun u _ => b u)
        rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing,mul_one,
          Nat.cast_ofNat] at r
        exact r
      have t := sum_le_sum v
      rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing,Nat.cast_ofNat] at t
      linarith only [t]
    rw [add_zero]
    apply (sum_le_sum fun y i => h.across_edge
      (((gap G).mem_neighborFinset x y).mp i)).trans
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing,
      ← hit,h.single_hit]
    norm_num
  rw [third,← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,trace]
  simp only [diag_apply]
  have b := sum_le_sum (s := univ) (fun x _ => g x)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,card_univ,
    mul_comm _ (5:ℝ),mul_comm _ (14:ℝ)] at b
  exact b

end Frame
#print axioms Frame.third_discount
end Bounds552.Cubic
