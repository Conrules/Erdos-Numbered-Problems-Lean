import ErdosGraph3.CubeMinusEdgePayment

/-!
# The sharp leading term for the middle range of degrees

Here X is allowed to exceed the square root of the
current number of vertices. This allows low degree vertices
to be removed while keeping the same comparison scale.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

variable {X Y : ℝ}

lemma middle_calc (hx : 64 ≤ X) (hy : Y^2 = X) (y : 0 ≤ Y)
    (s : 0 ≤ N) (b : N ≤ X^2) (l : 0 ≤ L) (g : L ≤ 4*N*√N)
    (p : 6*X^2*L ≤ 2*N*L + 750*N^2 + 2*N*(√2*X)^3 + 520*X*Y*L) :
    L ≤ √2*N*X + 544*N*Y := by
  have x : 0 < X := by linarith
  have w : 750 ≤ 96*Y := by nlinarith
  have v : √N ≤ X := by nlinarith [sq_sqrt s,sqrt_nonneg N]
  have m := g.trans (mul_le_mul_of_nonneg_left v (by positivity))
  have a := mul_le_mul_of_nonneg_left m (show 0 ≤ 520*X*Y by positivity)
  have c := mul_le_mul_of_nonneg_right b l
  have d := mul_le_mul_of_nonneg_right b s
  have e := mul_le_mul_of_nonneg_right w (show 0 ≤ N*X^2 by positivity)
  rw [mul_pow,pow_succ (√2) 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at p
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos x)
  linarith only [p,a,c,d,e]

theorem middle (no : ¬cutCube ⊑ G) (hx : 64 ≤ X) (hy : Y^2 = X) (y : 0 ≤ Y)
    (s : (Fintype.card V:ℝ) ≤ X^2)
    (lo : ∀ v, 7*X ≤ 10*D G v) (hi : ∀ v, 1024*(D G v:ℝ) ≤ X^2) :
    (volume G:ℝ) ≤ √2*Fintype.card V*X + 544*Fintype.card V*Y := by
  apply middle_calc hx hy y (by positivity) s (by positivity) (volume_rough no)
  have f : (walks G:ℝ) ≤ 2*Fintype.card V*(volume G:ℝ) + 3*second G +
      2*triSum G + 750*(Fintype.card V:ℝ)^2 := by exact_mod_cast fine no
  linarith only [f,payment no hx hy y lo hi]

#print axioms middle_calc
#print axioms middle
end Bounds766.EdgeCube
