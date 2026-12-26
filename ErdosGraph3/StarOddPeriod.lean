import ErdosGraph3.StarHalfStep
import ErdosGraph3.StarIntegral

/-!
# The obstruction for an odd rotation period

At degree divisible by four, an odd period for the
defect two-factor forces the degree minus three to
divide nine. The proof uses integral matrices, reduction
modulo two, and the ranks of real projections.
-/

noncomputable section
namespace Bounds552.Two
open SimpleGraph Equiv Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {m l : ℕ} {p : Perm V}

theorem odd_period (h : Near G m 2) (large : 2 < m) (four : 4 ∣ m+1)
    (rot : Rotation (gap G) p) (per : p^(2*l+1) = 1) :
    (m:ℤ)-2 ∣ 9 := by
  have c := integer_comm h
  rw [rotate_matrix rot] at c
  obtain ⟨q,u,k,t⟩ := half_rotation per c
  obtain ⟨r,v,_,b⟩ := half_rotation k t
  have a : adj (gap G) = (steps q).w 2 := (rotate_matrix rot).trans (double_matrix u)
  have z := trace_single q (no_half rot u v b)
  have e := integer_sq h
  rw [a] at e
  have m3 : ∃ i, m = 4*i+3 := by
    obtain ⟨i,hi⟩ := four
    exact ⟨i-1,by omega⟩
  have f : 4 ∣ 1+2*(m+1)+Fintype.card V := by
    rw [h.size]
    have u := dvd_mul_of_dvd_left four m
    omega
  have ta : (adj G).trace = 0 := by simp [adj,Matrix.trace]
  have tr := total_trace (steps q) (step_period k) t (ones_step q) (ones_comm q) e m3 f ta z
  exact apply_projection (steps q) h large (step_period k) a t (ones_step q) (ones_comm q) tr

#print axioms odd_period
end Bounds552.Two
