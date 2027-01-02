import ErdosGraph3.StarCubicThird

/-!
# Removing the endpoints in the cross count

For each oriented defect edge x-y, remove y and x from
the two triples. The remaining two-by-two count is at most
three. The removed row and column together contribute two
minus the indicator of the matching.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

lemma three {S T : Finset V} (g : Thin G) (a : #S = 2) (b : #T = 2) :
    ∑ x ∈ T, hit G S x ≤ 3 := by
  have r (x : V) : 2*hit G S x ≤ hit G S x * (hit G S x-1) + 2 := by
    rw [hit_card]
    let t := #(S ∩ G.neighborFinset x)
    have : t ≤ 1 ∨ 2 ≤ t := by omega
    change 2*(t:ℝ) ≤ (t:ℝ) * (t-1) + 2
    rcases this with l|l
    · have w : (t:ℝ) ≤ 1 := by exact_mod_cast l
      nlinarith only [mul_nonneg (sub_nonneg.mpr w)
        (show 0 ≤ 2-(t:ℝ) by linarith only [w])]
    have w : 2 ≤ (t:ℝ) := by exact_mod_cast l
    nlinarith only [mul_nonneg (sub_nonneg.mpr w)
      (show 0 ≤ (t:ℝ)-1 by linarith only [w])]
  have q := g.pairs S T
  rw [a] at q
  have w := sum_le_sum (s := T) (fun x _ => r x)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,b] at w
  norm_num at q w
  linarith only [q,w]

namespace Frame
variable (h : Frame G m)

include h

lemma single_hit (x : V) : hit G ((gap G).neighborFinset x) x = 1 := by
  rw [hit_card,inter_comm]
  change (#(unpaired G x):ℝ) = 1
  rw [h.count,Nat.cast_one]

lemma across_edge (e : (gap G).Adj x y) :
    (M (gap G) * (M G * M (gap G))) x y ≤ 5 - M G x y := by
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
  have f : hit G (S.erase y) x + M G x y = 1 :=
    (sum_erase_add S (fun v => M G x v) i).trans (h.single_hit x)
  have g : hit G T y = 1 := h.single_hit y
  linarith only [f,g,three h.thin r s]

theorem third_sharp : third G ≤ 14*(Fintype.card V:ℝ) := by
  have g (x : V) :
      ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x ≤ 14 := by
    rw [show ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x =
      ∑ y ∈ (gap G).neighborFinset x, (M (gap G) * (M G * M (gap G))) x y from
        (gap G).mul_adjMatrix_apply _ _ _]
    apply (sum_le_sum fun y i => h.across_edge
      (((gap G).mem_neighborFinset x y).mp i)).trans
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing,
      ← hit,h.single_hit]
    norm_num
  rw [third,← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,trace]
  simp only [diag_apply]
  have b := sum_le_sum (s := univ) (fun x _ => g x)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at b
  exact b
end Frame
#print axioms three
#print axioms Frame.across_edge
#print axioms Frame.third_sharp
end Bounds552.Cubic
