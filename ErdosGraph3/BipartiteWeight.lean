import ErdosGraph3.BipartiteCube

/-!
# A third-moment obstruction in rational coordinates

The two sums of squares for 2XU−rU and 2XP+rP allow the
unknown residual rank to be eliminated. The only input about
the signs of entries is nonnegativity of X and E+M.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P : Matrix V V ℚ}
  {s : ℕ} {d t r c : ℚ} {L : Finset V}

local notation "B" => cut L X
local notation "M" => cut L (J V)
local notation "W" => X*P
local notation "l" => (#L:ℚ)

omit [DecidableEq V] in
theorem matrix_length (Z : Matrix V V ℚ) :
    0 ≤ (Zᵀ * Z).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq V] in
theorem cube_le {A D : Matrix V V ℚ} {u : ℚ}
    (ha : Aᵀ = A) (hd : Dᵀ = D) (hv : A*A*D = u • D) (q : ℚ) :
    4*q*(A*(D*D)).trace ≤ (q^2+4*u)*(D*D).trace := by
  have f : (A*D)ᵀ * (A*D) = u • (D*D) := by
    rw [transpose_mul,ha,hd,mul_assoc,← mul_assoc A A,hv,Matrix.mul_smul]
  have e : (A*D)ᵀ*D = D*(A*D) := by rw [transpose_mul,ha,hd,mul_assoc]
  have m : (D*(A*D)).trace = (A*(D*D)).trace := by rw [trace_mul_comm,mul_assoc]
  have w := matrix_length ((2:ℚ) • (A*D) - q • D)
  simp only [transpose_sub,transpose_smul,hd,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,f,e,trace_sub,trace_smul,smul_eq_mul,m] at w
  linarith only [w]

namespace Stage
variable (a : Stage X E P s d t r L)
include a

theorem rank_weight (q : ℚ) :
    4*q*l ≤ (q^2+4*(s:ℚ))*P.trace := by
  have g : W*P = W := by rw [mul_assoc,a.proj.proj]
  have w := matrix_length ((2:ℚ) • W + q • P)
  simp only [transpose_add,transpose_smul,a.symW,a.proj.symmetric,add_mul,mul_add,
    Matrix.smul_mul,Matrix.mul_smul,g,a.pw,a.proj.proj,trace_add,trace_smul,
    smul_eq_mul,a.reg.norm a.proj,a.tr] at w
  linarith only [w]

theorem cube_test
    (pos : ∀ i j, 0 ≤ X i j) (short : ∀ i j, 0 ≤ E i j + M i j)
    (q : ℚ) (hq : 0 ≤ q) :
    4*q*((2*(s:ℚ)-r)*l-r^3) ≤ (q^2+4*(s:ℚ))*s*r := by
  have hl : 0 < l := by exact_mod_cast a.present
  have h := div_mul_cancel₀ r hl.ne'
  have v := cube_le a.reg.symm (a.symMiddle _) (a.middle_action h) q
  rw [a.middle_norm h] at v
  have z := a.middle_cube h pos short
  linarith only [v,mul_le_mul_of_nonneg_left z hq,
    mul_le_mul_of_nonneg_left (a.rank_weight q) (Nat.cast_nonneg (α := ℚ) s)]

theorem cube_gap
    (pos : ∀ i j, 0 ≤ X i j) (short : ∀ i j, 0 ≤ E i j + M i j)
    (hr : 0 < r) (hb : r^2+12*r+4 ≤ 4*(s:ℚ)) : False := by
  have h := a.cube_test pos short r hr.le
  rw [a.gap] at h
  have j : 4*((2*(s:ℚ)-r)*((s:ℚ)+r)-r^3) ≤ (r^2+4*(s:ℚ))*s := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h]
  have hv := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℚ) s)
  have hw := mul_le_mul_of_nonneg_right hb hr.le
  linarith only [j,hv,hw,hb,hr,sq_nonneg r]

end Stage
#print axioms Stage.cube_test
#print axioms Stage.cube_gap
end Bounds558.Trace
