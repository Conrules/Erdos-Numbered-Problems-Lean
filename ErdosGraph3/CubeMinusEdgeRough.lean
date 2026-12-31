import ErdosGraph3.CubeMinusEdgeMean

/-!
# A uniform bound and the main inequality for volume

Write the total degree as the volume. The coarse walk
estimate already bounds this volume by 4 n^(3/2).
In the finer estimate take the tangent at √(2n).
The only non-quadratic error terms are the sum of
squared degrees and a weighted count of triangles.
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

lemma rough_volume {W : ℝ} (h : 0 < N)
    (lo : 3*(3*√N)^2*L ≤ W+2*N*(3*√N)^3)
    (hi : W ≤ 13*N*L) : L ≤ 4*N*√N := by
  rw [mul_pow,mul_pow,pow_succ (√N) 2,sq_sqrt h.le] at lo
  apply le_of_mul_le_mul_left _ h
  linarith only [lo,hi,mul_nonneg (sq_nonneg N) (sqrt_nonneg N)]

theorem volume_rough (no : ¬cutCube ⊑ G) :
    (volume G:ℝ) ≤ 4*Fintype.card V*√(Fintype.card V) := by
  by_cases h : Nonempty V
  · exact rough_volume (by exact_mod_cast Fintype.card_pos)
      (mean G (by positivity)) (by exact_mod_cast rough no)
  let _ : IsEmpty V := not_nonempty_iff.mp h
  simp [volume]

lemma tangent {W : ℝ} (h : 0 ≤ N)
    (lo : 3*(√2*√N)^2*L ≤ W+2*N*(√2*√N)^3)
    (hi : W ≤ 2*N*L + 3*C + 2*E + 750*N^2) :
    4*N*L ≤ 4*√2*N^2*√N + 3*C + 2*E + 750*N^2 := by
  rw [mul_pow,mul_pow,pow_succ (√N) 2,sq_sqrt h,pow_succ (√2) 2,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at lo
  linarith only [lo,hi]

theorem volume_main (no : ¬cutCube ⊑ G) :
    4*(Fintype.card V:ℝ)*volume G ≤
    4*√2*(Fintype.card V:ℝ)^2*√(Fintype.card V) +
      3*second G + 2*triSum G + 750*(Fintype.card V:ℝ)^2 :=
  tangent (by positivity) (mean G (by positivity)) (by exact_mod_cast fine no)

#print axioms volume_rough
#print axioms volume_main
end Bounds766.EdgeCube
