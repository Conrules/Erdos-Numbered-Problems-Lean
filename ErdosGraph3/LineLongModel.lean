import ErdosGraph3.LineWalk
import ErdosGraph3.LineExactWalk
import ErdosGraph3.LineDensity

/-!
# Support and size of a walk density

The kernel with index n is the transition density for n+1
steps. A single walk guarantees a density of at least the
volume divided by d^(n+2). The statement includes vertices
of zero mass via their active representatives.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph
namespace Root
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Root G)

def density (n : ℕ) := (a.walk.kernel n).K

theorem density_nonneg (n : ℕ) (x y : V) : 0 ≤ a.density n x y := a.walk.kernel_nn n x y

theorem density_succ (n : ℕ) (x y : V) :
    a.density (n+1) x y = ∑ z, (if G.Adj (a.home x) z then
      1/deg G (a.home x) else 0)*a.density n z y := by
  change (∑ z, a.law.mass z*a.transition x z*a.density n z y) = _
  simp_rw [a.row_weight]

theorem no_walk {n : ℕ} {x y : V}
    (h : ¬via G (n+1) (a.home x) (a.home y)) :
    a.density n x y = 0 := by
  induction n generalizing x with
  | zero =>
    rw [via_one] at h
    change a.transition x y = 0
    rw [transition,if_neg h]
  | succ n ih =>
    rw [a.density_succ]
    apply sum_eq_zero
    intro z _
    by_cases e : G.Adj (a.home x) z
    · have t : ¬via G (n+1) (a.home z) (a.home y) := by
        rw [a.stays e.symm]
        exact fun hh => h ⟨z,e,hh⟩
      rw [ih t,mul_zero]
    rw [if_neg e,zero_mul]

theorem walk_bound {n : ℕ} {x y : V} {d : ℝ} (cap : ∀ z, deg G z ≤ d)
    (h : via G (n+1) (a.home x) (a.home y)) :
    vol G ≤ d^(n+2)*a.density n x y := by
  have hd : 0 < d := (a.live x).trans_le (cap _)
  induction n generalizing x with
  | zero =>
    rw [via_one] at h
    change vol G ≤ d^2*a.transition x y
    rw [transition,if_pos h,← mul_div_assoc,le_div_iff₀ (mul_pos (a.live x) (a.live y))]
    have m := mul_le_mul (cap (a.home x)) (cap (a.home y)) (a.live y).le hd.le
    rw [pow_two,mul_comm (vol G)]
    exact mul_le_mul_of_nonneg_right m a.nz.le
  | succ n ih =>
    obtain ⟨z,e,t⟩ := h
    have u := a.live x
    have hz := a.stays e.symm
    rw [← hz] at t
    have b := ih t
    have nn (w : V) (_ : w ∈ univ) :
        0 ≤ (if G.Adj (a.home x) w then 1/deg G (a.home x) else 0)*a.density n w y := by
      split
      · exact mul_nonneg (by positivity) (a.density_nonneg _ _ _)
      exact (zero_mul _).symm.le
    have low := single_le_sum nn (mem_univ z)
    rw [if_pos e,← a.density_succ] at low
    have sub : a.density n z y ≤ d*a.density (n+1) x y := by
      have s := mul_le_mul_of_nonneg_left low u.le
      rw [← mul_assoc,mul_one_div,div_self u.ne',one_mul] at s
      exact s.trans (mul_le_mul_of_nonneg_right (cap _) (a.density_nonneg _ _ _))
    rw [show n+1+2=n+2+1 by omega,pow_succ,mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left sub (by positivity))

end Root

#print axioms Root.density_succ
#print axioms Root.no_walk
#print axioms Root.walk_bound
end Bounds934
