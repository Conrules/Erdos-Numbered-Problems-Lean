import ErdosGraph3.StarCubicQuartic
import ErdosGraph3.StarCubicSpectrum

/-!
# A quartic sign count for the shifted adjacency matrix

The scalar estimate sums to tr(D²). The even integer
includes the shifted principal direction.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix

def quartMix {V : Type} [Fintype V] (B D : Matrix V V ℝ) :=
  mixed 28 B D + (5/32)*(B*(D*(D*(D*D)))).trace

variable {V : Type} [Fintype V] [DecidableEq V] {B D U : Matrix V V ℝ}
  {t : ℝ} {f g : V → ℝ}

lemma quart_eq (b : Acts B U f) (d : Acts D U g) (u : U * star U = 1)
    (v : star U * U = 1) :
    quartMix B D = ∑ j, quart (f j) (g j) := by
  rw [quartMix,mixed_eq b d u v,(b.mul (d.mul (d.mul (d.mul d)))).trace u v,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [quart_expand]
  ring

theorem quart_count {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : B.IsHermitian) (e : B*B+M H = (28:ℝ) • (1 : Matrix V V ℝ))
    (ht : 5 ≤ t) (tm : t^2 = 28)
    (reg : ∀ x, H.degree x = 3) (ev : Even (Fintype.card V)) :
    ∃ a : ℤ, Even a ∧
      |351232*t*(a:ℝ) - quartMix B (M H)| ≤ (M H * M H).trace := by
  obtain ⟨U,f,y,u,v⟩ := eigenbasis b
  let g := fun j => 28 - (f j)^2
  have w : Acts (M H) U g := y.partner e
  have bound (i : V) : |g i| ≤ 3 := by
    simpa only [Nat.cast_ofNat] using radius reg (column_ne v i) (w i)
  refine ⟨∑ i, sign (f i),even_signs f ev,?_⟩
  rw [Int.cast_sum,quart_eq y w u v,(w.mul w).trace u v,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  have r : (f i)^2 = 28 - g i := by unfold g; ring
  simpa only [pow_two] using quart_sign ht tm r (bound i)
#print axioms quart_eq
#print axioms quart_count
end Bounds552.Cubic
