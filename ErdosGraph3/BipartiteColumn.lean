import ErdosGraph3.BipartiteLocal

/-!
# Bounding the projection diagonal

In the 26-row rectangle, the integer columns of YB and Y(B²−I)
have sums 32 and 120 respectively. Consecutive integer bounds
give sums of squares at least 44 and 560. The last square in
the polynomial identity has column sum 56 on just 13 rows.
Together these force each diagonal entry of P below 7/30.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

omit [Fintype V] [DecidableEq V] in
theorem int_lower (M : Matrix H V ℚ) (i : V) (u : ℤ)
    (ints : ∀ j, ∃ n : ℤ, M j i = n) :
    (2*(u:ℚ)+1)*(∑ j, M j i) - Fintype.card H*(u:ℚ)*(u+1) ≤ (Mᵀ*M) i i := by
  have f (j : H) (_ : j ∈ univ) :
      (2*(u:ℚ)+1)*M j i - u*(u+1:ℚ) ≤ M j i * M j i := by
    obtain ⟨n,e⟩ := ints j
    rw [e]
    have w : 0 ≤ (n-u)*(n-(u+1)) := by
      rcases le_or_gt n u with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact mul_nonneg (by omega) (by omega)
    have z : 0 ≤ ((n:ℚ)-u)*(n-(u+1:ℚ)) := by exact_mod_cast w
    linarith only [z]
  have a := sum_le_sum f
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at a
  simpa only [Matrix.mul_apply,transpose_apply] using a

namespace Panel
variable (g : Panel B E Y)
include g

theorem ib : Trace.integral B := by
  intro i j
  rcases g.bits i j with h|h
  · exact ⟨0,by simp [h]⟩
  exact ⟨1,by simp [h]⟩

theorem integer_mul {A : Matrix V V ℚ} (ha : Trace.integral A)
    (i : V) (j : H) : ∃ n : ℤ, (Y*A) j i = n := by
  have f (k : V) : ∃ n : ℤ, Y j k * A k i = n := by
    rcases g.hits j k with h|h
    · exact ⟨0,by simp [h]⟩
    rw [h,one_mul]
    exact ha _ _
  choose a e using f
  exact ⟨∑ k, a k,by simp only [Matrix.mul_apply,e,Int.cast_sum]⟩

theorem col_sum (A : Matrix V V ℚ) (i : V) :
    ∑ j, (Y*A) j i = 8*∑ j, A j i := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← Finset.sum_mul,g.col,Finset.mul_sum]

theorem first (i : V) : 44 ≤ ((Y*B)ᵀ*(Y*B)) i i := by
  have f := int_lower _ i 1 (g.integer_mul g.ib i)
  rw [g.high,g.col_sum,g.bcol] at f
  norm_num only at f
  exact f

theorem second (i : V) : 560 ≤ ((Y*quad B)ᵀ*(Y*quad B)) i i := by
  have id : Trace.integral (1 : Matrix V V ℚ) := by
    intro x y
    by_cases hx : x = y
    · subst y; exact ⟨1,by norm_num [Matrix.one_apply]⟩
    exact ⟨0,by simp [hx]⟩
  have h : ∑ j, quad B j i = 15 := by
    rw [show (∑ j, quad B j i) = (J V*quad B) i i by simp [Matrix.mul_apply]]
    rw [quad,mul_sub,mul_one,← mul_assoc,g.jb,Matrix.smul_mul,g.jb]
    norm_num
  have f := int_lower _ i 4 (g.integer_mul ((g.ib.product g.ib).diff id) i)
  rw [g.high,g.col_sum] at f
  change (2*((4:ℤ):ℚ)+1)*(8*∑ j, quad B j i) - _ ≤ _ at f
  rw [h] at f
  norm_num only at f
  exact f

theorem third (p : Projector E P) (i : V) :
    (56:ℚ)^2/13 ≤ ((cubic B*(1-P))ᵀ*(cubic B*(1-P)) : Matrix V V ℚ) i i := by
  let Z : Matrix V V ℚ := cubic B*(1-P)
  have j : J V * P = 0 := p.vanish g.je
  have z : ∑ k, Z k i = 56 := by
    rw [show (∑ k, Z k i) = (J V*Z) i i by simp [Matrix.mul_apply]]
    rw [show Z = cubic B*(1-P) from rfl,← mul_assoc,g.jb3,Matrix.smul_mul,
      mul_sub,mul_one,j,sub_zero]
    norm_num
  have a : 0 ≤ ∑ k, (Z k i - 56/13)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,g.low,← Finset.sum_mul,← Finset.mul_sum,z] at a
  change _ ≤ (Zᵀ*Z) i i
  simp only [Matrix.mul_apply,transpose_apply,← sq]
  linarith only [a]

theorem small (p : Projector E P) (i : V) : P i i < 7/30 := by
  have jp : J V * P = 0 := p.vanish g.je
  have x : B*B*P = (9:ℚ) • P - E := by
    obtain ⟨D,a⟩ := p.through
    have v : E*D = P := a.symm
    rw [a,← mul_assoc,eq_sub_of_add_eq g.action,sub_mul,Matrix.smul_mul,
      mul_assoc E E,v,p.right]
  have w := congrArg (fun A : Matrix V V ℚ => A i i) (g.column_identity p)
  have w₃ := g.third p i
  simp only [mul_sub _ 1 P,mul_one,add_mul,Matrix.smul_mul,one_mul,jp,x,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.zero_apply,if_true,smul_eq_mul,g.hollow,g.diag,Trace.J_entry] at w w₃
  linarith only [g.first i,g.second i,w₃,w]

end Panel
#print axioms Panel.small
end Bounds558.Thirteen
