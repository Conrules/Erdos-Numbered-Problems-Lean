import ErdosGraph3.LineWalk
import ErdosGraph3.LineScreen

/-!
# Turning a dense short-line graph into a support indicator

One common neighbour gives a two-step density of at least
2m/d³. The strict support argument only uses this one witness,
even if many two-step walks have the same endpoints.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph
namespace Root
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (r : Root G)

def mark (x y : V) : ℝ := if joint G (r.home x) (r.home y) then 1 else 0

omit [Fintype V] in
theorem sym_mark (x y : V) : r.mark x y = r.mark y x := by
  have h : joint G (r.home x) (r.home y) ↔ joint G (r.home y) (r.home x) := by
    simp only [joint,and_comm]
  unfold mark
  by_cases e : joint G (r.home x) (r.home y)
  · rw [if_pos e,if_pos (h.mp e)]
  rw [if_neg e,if_neg (mt h.mpr e)]

omit [Fintype V] in
theorem marked {x y : V} (h : joint G (r.home x) (r.home y)) : r.mark x y = 1 :=
  if_pos h

omit [Fintype V] in
theorem mark_nn (x y : V) : 0 ≤ r.mark x y := by unfold mark; split <;> norm_num

theorem K_is_sum (x y : V) : r.walk.K x y =
    ∑ z, r.law.mass z*(r.transition x z*r.transition z y) := r.walk.K_formula x y

theorem unmarked (x y : V) (h : r.mark x y = 0) : r.walk.K x y = 0 := by
  rw [r.K_is_sum]
  apply sum_eq_zero
  intro z _
  by_cases e : G.Adj (r.home x) (r.home z)
  · have f : ¬G.Adj (r.home z) (r.home y) := by
      intro f
      have one := r.marked (x := x) (y := y) ⟨r.home z,e,f.symm⟩
      linarith only [h,one]
    unfold transition
    rw [if_neg f,mul_zero,mul_zero]
  unfold transition
  rw [if_neg e,zero_mul,mul_zero]

theorem through_middle {x y z : V} (e : G.Adj (r.home x) z) (f : G.Adj (r.home y) z) :
    vol G / (deg G (r.home x) * deg G (r.home y) * deg G z) ≤ r.walk.K x y := by
  rw [r.K_is_sum]
  have h (w : V) (_ : w ∈ univ) : 0 ≤ r.law.mass w*(r.transition x w*r.transition w y) :=
    mul_nonneg (r.law.nn w) (mul_nonneg (r.trans_nonneg x w) (r.trans_nonneg w y))
  apply le_trans _ (single_le_sum h (mem_univ z))
  have hz : r.home z = z := r.stays e.symm
  unfold transition
  rw [hz,if_pos e,if_pos f.symm]
  change _ ≤ deg G z / vol G * _
  have hv := r.nz
  have a := r.live x
  have b := r.live y
  have c := deg_pos G e.symm
  apply le_of_eq
  field_simp

theorem mark_bound_at {d t : ℝ} (ht : 0 ≤ t) (cap : ∀ x, deg G x ≤ d) (many : d^3 ≤ t*vol G)
    (x y : V) : r.mark x y ≤ t*r.walk.K x y := by
  unfold mark
  split
  · rename_i h
    obtain ⟨z,e,f⟩ := h
    apply le_trans _ (mul_le_mul_of_nonneg_left (r.through_middle e f) ht)
    have hn := r.live x
    have ho := r.live y
    have hz := deg_pos G e.symm
    have hd : 0 < d := hn.trans_le (cap _)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    apply le_trans _ many
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (cap _) (cap _) ho.le hd.le)
      (cap _) hz.le (mul_nonneg hd.le hd.le)
  exact mul_nonneg ht (r.walk.K_nn _ _)

theorem screen_at {d t : ℝ} (ht : 0 ≤ t) (cap : ∀ x, deg G x ≤ d) (many : d^3 ≤ t*vol G)
    (h : Near G) : Nonempty (Screen r.walk t) := by
  refine ⟨⟨r.mark,?_,r.sym_mark,r.mark_bound_at ht cap many,r.unmarked,?_⟩⟩
  · intro x y
    unfold mark; split <;> simp
  intro x u y v e f
  have hx := r.trans_adj (x := x) (y := u) e
  have hy := r.trans_adj (x := y) (y := v) f
  have a := r.mark_nn x y
  have b := r.mark_nn x v
  have c := r.mark_nn u y
  have d := r.mark_nn u v
  rcases h _ _ _ _ hx hy with k|k|k|k
  · rw [r.marked k]; linarith only [b,c,d]
  · rw [r.marked k]; linarith only [a,c,d]
  · rw [r.marked k]; linarith only [a,b,d]
  rw [r.marked k]; linarith only [a,b,c]

theorem mark_bound {d : ℝ} (cap : ∀ x, deg G x ≤ d) (many : d^3 ≤ p*vol G)
    (x y : V) : r.mark x y ≤ p*r.walk.K x y :=
  r.mark_bound_at p_pos.le cap many x y

theorem screen {d : ℝ} (cap : ∀ x, deg G x ≤ d) (many : d^3 ≤ p*vol G)
    (h : Near G) : Nonempty (Screen r.walk) :=
  r.screen_at p_pos.le cap many h

end Root

#print axioms Root.screen_at

#print axioms Root.through_middle
#print axioms Root.mark_bound
#print axioms Root.screen
end Bounds934
