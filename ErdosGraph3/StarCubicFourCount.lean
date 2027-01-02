import ErdosGraph3.StarCubicApproxFour
import ErdosGraph3.StarCubicSpectrum

/-!
# Summing the sign estimate at the lower endpoint

Commutation supplies the common eigenbasis. The trace of
the defect matrix vanishes, so the middle coefficient of
the quadratic error majorant costs nothing after summation.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix

theorem small_sign {x z : ℝ} (hz : |z| ≤ 3) (e : x^2 = 4-z) :
    |10000*(sign x:ℝ) - approx4 x z| ≤ soft z := by
  obtain ⟨l,u⟩ := abs_le.mp hz
  have p : 20 ≤ 20*|x| := by nlinarith only [sq_abs x,e,u,abs_nonneg x]
  have q : 20*|x| ≤ 53 := by nlinarith only [sq_abs x,e,l,abs_nonneg x]
  have b := approx4_interval p q
  rw [sq_abs,e,sub_sub_cancel] at b
  by_cases r : x < 0
  · rw [sign,if_pos r,Int.cast_neg,Int.cast_one]
    rw [abs_of_neg r,approx4] at b
    rw [approx4]
    convert b using 2
    ring
  rw [sign,if_neg r,Int.cast_one,mul_one,abs_sub_comm]
  rwa [abs_of_nonneg (not_lt.mp r)] at b

def mix4 {V : Type} [Fintype V] (B D : Matrix V V ℝ) :=
  5005*B.trace + 667*(B*D).trace + 166*(B*(D*D)).trace + 30*(B*(D*(D*D))).trace

variable {V : Type} [Fintype V] [DecidableEq V] {B D U : Matrix V V ℝ}
  {f g : V → ℝ}

lemma mix4_eq (b : Acts B U f) (d : Acts D U g) (u : U * star U = 1)
    (v : star U * U = 1) :
    mix4 B D = ∑ j, approx4 (f j) (g j) := by
  rw [mix4,b.trace u v,(b.mul d).trace u v,(b.mul (d.mul d)).trace u v,
    (b.mul (d.mul (d.mul d))).trace u v,mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold approx4
  ring

theorem small_count {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : B.IsHermitian) (e : B*B+M H = (4:ℝ) • (1 : Matrix V V ℝ))
    (reg : ∀ x, H.degree x = 3) (ev : Even (Fintype.card V)) :
    ∃ a : ℤ, Even a ∧
      |10000*(a:ℝ) - mix4 B (M H)| ≤
        55*(Fintype.card V:ℝ) + 48*(M H * M H).trace := by
  obtain ⟨U,f,y,u,v⟩ := eigenbasis b
  let g := fun j => 4 - (f j)^2
  have w : Acts (M H) U g := y.partner e
  have bound (i : V) : |g i| ≤ 3 := by
    simpa only [Nat.cast_ofNat] using radius reg (column_ne v i) (w i)
  refine ⟨∑ i, sign (f i),even_signs f ev,?_⟩
  rw [Int.cast_sum,mix4_eq y w u v,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have a : (M H).trace = 0 := trace_adjMatrix ..
  calc
    _ ≤ ∑ j, soft (g j) := by
      refine sum_le_sum fun i _ => small_sign (bound i) ?_
      unfold g
      ring
    _ = _ := by
      simp only [soft,pow_two]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
        card_univ,← w.trace u v,a,mul_zero,add_zero,(w.mul w).trace u v,mul_comm _ (55:ℝ)]
#print axioms small_sign
#print axioms mix4_eq
#print axioms small_count
end Bounds552.Cubic
