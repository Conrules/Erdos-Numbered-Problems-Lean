import ErdosGraph3.StarBasis
import ErdosGraph3.StarSign

/-!
# Counting signs by three mixed traces

A finite-dimensional integrality test. The error summed over
the spectrum uses tr(D^2), not the order times the square of the
maximum degree.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical

def mix {V : Type} [Fintype V] (m : ℝ) (B D : Matrix V V ℝ) :=
  8*m^2*B.trace + 4*m*(B*D).trace + 3*(B*(D*D)).trace

variable {V : Type} [Fintype V] [DecidableEq V] {B D U : Matrix V V ℝ}
  {m t : ℝ} {f g : V → ℝ}

theorem Acts.mixed (b : Acts B U f) (d : Acts D U g) (u : U * star U = 1)
    (v : star U * U = 1) (m : ℝ) :
    mix m B D = ∑ j, approx m (f j) (g j) := by
  rw [mix,b.trace u v,(b.mul d).trace u v,(b.mul (d.mul d)).trace u v,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold approx
  ring

theorem spectral_count {H : SimpleGraph V} [DecidableRel H.Adj] {r : ℕ}
    (b : B.IsHermitian) (e : B*B+M H = m • (1 : Matrix V V ℝ))
    (hp : 0 < m) (ht : 0 ≤ t) (tm : t^2 = m)
    (reg : ∀ x, H.degree x = r) (hr : (r : ℝ) ≤ m) (ev : Even (Fintype.card V)) :
    ∃ a : ℤ, Even a ∧
      |8*m^2*t*(a : ℝ) - mix m B (M H)| * t ≤ 8*r*(M H * M H).trace := by
  obtain ⟨U,f,y,u,v⟩ := eigenbasis b
  let g := fun j => m - (f j)^2
  have w : Acts (M H) U g := y.partner e
  have bound (i : V) : |g i| ≤ r := radius reg (column_ne v i) (w i)
  refine ⟨∑ i, sign (f i),even_signs f ev,?_⟩
  rw [Int.cast_sum,y.mixed w u v,(w.mul w).trace u v,mul_sum,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ht).trans
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have r' : (f i)^2 = m - g i := by unfold g; ring
  simpa only [pow_two] using approx_sign hp ht tm r' (bound i) hr

#print axioms spectral_count
end Bounds552
