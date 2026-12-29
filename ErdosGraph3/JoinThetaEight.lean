import ErdosGraph3.JoinThetaCube
import ErdosGraph3.JoinThetaUniform

/-!
# The cube and the cube plus a diagonal

For either forbidden graph the edge bound has leading term
2^(−4/5) n^(8/5). In particular it is at most (23/40)n^(8/5)
for n≥2^120. Compare Füredi, arXiv:1307.1062, Theorems 8 and
13 and equation (17), and the Erdős–Simonovits link argument
discussed there. Here we control the overlap of neighbourhoods
within the original graph.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

open Bounds567.Cube
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℝ}

theorem diagonal_bound (h : ¬cone 2 0 ⊑ G) :
    2*(G.edgeSet.ncard:ℝ) ≤
      (2:ℝ)^((1:ℝ)/5)*(Fintype.card V:ℝ)^((8:ℝ)/5) +
      4*(2:ℝ)^((4:ℝ)/15)*(Fintype.card V:ℝ)^((22:ℝ)/15) +
      (42/(2:ℝ)^((1:ℝ)/5))*(Fintype.card V:ℝ)^((7:ℝ)/5) := by
  have e := cone_free (by decide : 2 ≤ 2) h
  rwa [show coeff 2 = 2 by decide,show linear 2 0 = 42 by decide,
    Nat.cast_ofNat,Nat.cast_ofNat] at e

theorem cube_bound (h : ¬Q3 ⊑ G) :
    2*(G.edgeSet.ncard:ℝ) ≤
      (2:ℝ)^((1:ℝ)/5)*(Fintype.card V:ℝ)^((8:ℝ)/5) +
      4*(2:ℝ)^((4:ℝ)/15)*(Fintype.card V:ℝ)^((22:ℝ)/15) +
      (42/(2:ℝ)^((1:ℝ)/5))*(Fintype.card V:ℝ)^((7:ℝ)/5) :=
  diagonal_bound (fun p => h (cube_inside_cone.trans p))

lemma root_two : (2:ℝ)^((1:ℝ)/5) ≤ 1149/1000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 5 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),show (1:ℝ)/5*↑(5:ℕ) = 1 by norm_num,
    Real.rpow_one]
  norm_num

lemma diagonal_estimate (h : ¬cone 2 0 ⊑ G) (one : 1 ≤ r)
    (sz : (Fintype.card V:ℝ) = r^120) :
    2*(G.edgeSet.ncard:ℝ) ≤ 1149/1000*r^192 + 50*r^176 := by
  have hp : 0 ≤ r := by linarith
  have j := diagonal_bound h
  rw [sz,← Real.rpow_natCast_mul hp,← Real.rpow_natCast_mul hp,
    ← Real.rpow_natCast_mul hp] at j
  norm_num at j
  have s : (2:ℝ)^((4:ℝ)/15) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (4:ℝ)/15 ≤ 1)).trans_eq (Real.rpow_one _)
  have e : (42:ℝ)/2^((1:ℝ)/5) ≤ 42 :=
    div_le_self (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num))
  have v := mul_le_mul_of_nonneg_right s (pow_nonneg hp 176)
  have w := mul_le_mul_of_nonneg_right e (pow_nonneg hp 168)
  linarith only [j,mul_le_mul_of_nonneg_right root_two (pow_nonneg hp 192),v,w,
    pow_le_pow_right₀ one (by decide : 168 ≤ 176)]

theorem diagonal_large (h : ¬cone 2 0 ⊑ G) (g : 2 ≤ r)
    (sz : (Fintype.card V:ℝ) = r^120) :
    40*(G.edgeSet.ncard:ℝ) ≤ 23*r^192 := by
  have q := diagonal_estimate h (by linarith) sz
  have z := pow_le_pow_left₀ (by norm_num) g 16
  have u : (50000:ℝ) ≤ r^16 := le_trans (by norm_num) z
  linarith only [q,mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ r^176)]

#print axioms diagonal_bound
#print axioms cube_bound
#print axioms diagonal_large
end Bounds766.Join
