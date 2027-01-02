import ErdosGraph3.StarCubicDiscount

/-!
# The fourth mixed trace via the second

For each ordered two-step defect walk x-y-z, count red
edges between the two endpoint neighbourhoods. The three
returning walks at x give the second-trace contribution
three times. At most six cross edges occur on each of
the other six walks.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


def fourth (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (M G * (M (gap G) * (M (gap G) * (M (gap G) * M (gap G))))).trace

theorem fourth_bound (h : Near G m 3) :
    0 ≤ fourth G ∧ fourth G ≤ 3*second G + 36*(Fintype.card V:ℝ) := by
  let D := M (gap G)
  let R := D * (M G * D)
  have t (x z : V) : R x z ∈ Set.Icc (0:ℝ) 6 := by
    unfold R D
    rw [center]
    refine ⟨sum_nonneg (fun z _ => by rw [hit_card]; positivity),six h.thin ?_ ?_⟩
    all_goals rw [card_neighborFinset_eq_degree,h.missing]
  have p (x y : V) (e : y ∈ (gap G).neighborFinset x) :
      (R*D) x y ∈ Set.Icc (0:ℝ) (inside G (rest G x) + 12) := by
    rw [show (R*D) x y = ∑ z ∈ (gap G).neighborFinset y, R x z from
      (gap G).mul_adjMatrix_apply _ _ _]
    refine ⟨sum_nonneg (fun z _ => (t x z).1),?_⟩
    have a := ((gap G).mem_neighborFinset y x).mpr (((gap G).mem_neighborFinset _ _).mp e).symm
    rw [← sum_erase_add _ _ a]
    have c : R x x = inside G (rest G x) := by
      rw [← trim,inside]
      exact center G x x
    have b := sum_le_sum (s := ((gap G).neighborFinset y).erase x) (fun z _ => (t x z).2)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem a,card_neighborFinset_eq_degree,h.missing] at b
    norm_num at b
    linarith only [c,b]
  have g (x : V) :
      (R * D * D) x x ∈ Set.Icc (0:ℝ) (3 * inside G (rest G x) + 36) := by
    rw [show (R*D*D) x x = ∑ y ∈ (gap G).neighborFinset x, (R*D) x y from
      (gap G).mul_adjMatrix_apply _ _ _]
    refine ⟨sum_nonneg fun y i => (p x y i).1,?_⟩
    have v := sum_le_sum (s := (gap G).neighborFinset x) (fun y i => (p x y i).2)
    rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing,Nat.cast_ofNat] at v
    linarith only [v]
  have w : fourth G = (R*D*D).trace := by
    unfold R D fourth
    rw [← mul_assoc,← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,← mul_assoc]
  rw [w,trace]
  simp only [diag_apply]
  refine ⟨sum_nonneg fun x _ => (g x).1,?_⟩
  have b := sum_le_sum (s := univ) (fun x _ => (g x).2)
  rw [sum_add_distrib,← mul_sum,← second_eq,sum_const,nsmul_eq_mul,card_univ,
    mul_comm _ (36:ℝ)] at b
  exact b
#print axioms fourth_bound
end Bounds552.Cubic
