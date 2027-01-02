import ErdosGraph3.StarCubicAllEven

/-!
# A two-sided estimate for the third trace

A matching edge forces at least three cross edges by
commutation. For each of the two link edges the two
endpoint mates supply distinct cross edges.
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


lemma across_lower (e : (gap G).Adj x y) :
    2 + M G x y ≤ (M (gap G) * (M G * M (gap G))) x y := by
  let S := (gap G).neighborFinset x
  let T := (gap G).neighborFinset y
  rw [center]
  change 2 + M G x y ≤ ∑ z ∈ S, hit G T z
  by_cases p : G.Adj x y
  · have t : ∑ _ ∈ S, (1:ℝ) ≤ ∑ z ∈ S, hit G T z := by
      refine sum_le_sum fun z i => ?_
      rw [hit_card,Nat.one_le_cast]
      obtain ⟨w,a,b⟩ := h.toNear.switch p.symm (((gap G).mem_neighborFinset _ _).mp i)
      exact card_pos.mpr ⟨w,mem_inter.mpr ⟨((gap G).mem_neighborFinset _ _).mpr a,
        (G.mem_neighborFinset _ _).mpr b⟩⟩
    apply le_trans _ t
    norm_num [S,M,p,h.missing]
  have i : y ∈ S := ((gap G).mem_neighborFinset _ _).mpr e
  have j : x ∈ T := ((gap G).mem_neighborFinset _ _).mpr e.symm
  rw [← sum_erase_add S _ i,hit_comm,← sum_erase_add T _ j]
  have f : hit G (S.erase y) x + M G x y = 1 :=
    (sum_erase_add S (fun v => M G x v) i).trans (h.single_hit x)
  have g : hit G T y = 1 := h.single_hit y
  have v : 0 ≤ ∑ z ∈ T.erase x, hit G (S.erase y) z :=
    sum_nonneg fun _ _ => by rw [hit_card]; positivity
  linarith only [f,g,v,show M G x y = 0 by simp [M,p]]

theorem third_lower : 7*(Fintype.card V:ℝ) ≤ third G := by
  have g (x : V) :
      7 ≤ ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x := by
    rw [show ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x =
      ∑ y ∈ (gap G).neighborFinset x, (M (gap G) * (M G * M (gap G))) x y from
        (gap G).mul_adjMatrix_apply _ _ _]
    apply le_trans _ (sum_le_sum fun y i => h.across_lower
      (((gap G).mem_neighborFinset x y).mp i))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing,
      ← hit,h.single_hit]
    norm_num
  rw [third,← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,trace]
  simp only [diag_apply]
  have b := sum_le_sum (s := univ) (fun x _ => g x)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at b
  exact b

end Frame
#print axioms Frame.across_lower
#print axioms Frame.third_lower
end Bounds552.Cubic
