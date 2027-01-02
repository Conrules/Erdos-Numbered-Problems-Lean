import ErdosGraph3.StarCubicPolynomial
import ErdosGraph3.StarTrace

/-!
# Summing the cubic approximation over the spectrum

The symmetric shifted adjacency matrix and its cubic defect
partner have a common eigenbasis. Each sign contributes a
bounded error after rescaling.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix

def mixed {V : Type} [Fintype V] (m : ℝ) (B D : Matrix V V ℝ) :=
  16*m^3*B.trace + 8*m^2*(B*D).trace + 6*m*(B*(D*D)).trace + 5*(B*(D*(D*D))).trace

variable {V : Type} [Fintype V] [DecidableEq V] {B D U : Matrix V V ℝ}
  {m t : ℝ} {f g : V → ℝ}

lemma mixed_eq (b : Acts B U f) (d : Acts D U g) (u : U * star U = 1)
    (v : star U * U = 1) (m : ℝ) :
    mixed m B D = ∑ j, poly m (f j) (g j) := by
  rw [mixed,b.trace u v,(b.mul d).trace u v,(b.mul (d.mul d)).trace u v,
    (b.mul (d.mul (d.mul d))).trace u v,mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold poly
  ring

theorem count {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : B.IsHermitian) (e : B*B+M H = m • (1 : Matrix V V ℝ))
    (hp : 3 ≤ m) (ht : 0 ≤ t) (tm : t^2 = m)
    (reg : ∀ x, H.degree x = 3) (ev : Even (Fintype.card V)) :
    ∃ a : ℤ, Even a ∧
      |16*m^3*t*(a : ℝ) - mixed m B (M H)| * t ≤ 1296*(Fintype.card V:ℝ) := by
  obtain ⟨U,f,y,u,v⟩ := eigenbasis b
  let g := fun j => m - (f j)^2
  have w : Acts (M H) U g := y.partner e
  have bound (i : V) : |g i| ≤ 3 := by
    simpa only [Nat.cast_ofNat] using radius reg (column_ne v i) (w i)
  refine ⟨∑ i, sign (f i),even_signs f ev,?_⟩
  rw [Int.cast_sum,mixed_eq y w u v,mul_sum,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ht).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _ : V, (1296:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have r : (f i)^2 = m - g i := by unfold g; ring
      exact sign_bound hp ht tm r (bound i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
#print axioms mixed_eq
#print axioms count
end Bounds552.Cubic
