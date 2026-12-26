import ErdosGraph3.BipartiteCenter

/-!
# An integral lower bound on a rectangular part of the product

The high rows and low columns of XZ have entries l n - a
where n is an integer, l is the number of low columns, and
a=t(r-1). Since each restricted row has sum zero, summing
(n-1)(n-2) >= 0 along the row bounds its squared norm.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}
variable {r : ℚ} {M : Matrix V V ℚ}
variable {L T : Finset V} {g : ℚ} {Y Z : Matrix V V ℚ}

local notation "CL" => cut L X
local notation "ML" => cut L (J V)
local notation "DL" => keep L
local notation "YL" => peel X P L
local notation "ZL" => centered X P L r
variable (a : Stage X E P s d t r L)

def integral (X : Matrix V V ℚ) := ∀ i j, ∃ n : ℤ, X i j = n

omit [DecidableEq V] in
theorem integral.product (x : integral X) (y : integral Y) : integral (X*Y) := by
  choose A ha using x
  choose B hb using y
  intro i j
  refine ⟨∑ k, A i k * B k j,?_⟩
  simp only [Matrix.mul_apply,ha,hb,Int.cast_sum,Int.cast_mul]

omit [Fintype V] [DecidableEq V] in
theorem integral.diff (x : integral X) (y : integral Y) : integral (X-Y) := by
  intro i j
  obtain ⟨a,u⟩ := x i j
  obtain ⟨b,v⟩ := y i j
  exact ⟨a-b,by rw [Matrix.sub_apply,u,v,Int.cast_sub]⟩

omit [Fintype V] in
theorem integral.restrict (x : integral X) (L : Finset V) : integral (cut L X) := by
  intro i j
  by_cases e : i ∈ L ∧ j ∈ L
  · simpa only [cut,Matrix.of_apply,if_pos e] using x i j
  exact ⟨0,by simp [cut,e]⟩

omit [Fintype V] in
theorem integral_keep (L : Finset V) : integral (keep L) := by
  intro i j
  by_cases u : i = j
  · subst j
    by_cases h : i ∈ L
    · exact ⟨1,by simp [keep,h]⟩
    exact ⟨0,by simp [keep,h]⟩
  exact ⟨0,by simp [keep,u]⟩

theorem progression (a l v : ℚ) (n : ℤ) (e : v = l*n-a) :
    (a-l)*(2*l-a) + (3*l-2*a)*v ≤ v^2 := by
  have c : (0:ℤ) ≤ (n-1)*(n-2) := by
    rcases le_or_gt n 1 with h|h <;> nlinarith
  have h : (0:ℚ) ≤ ((n:ℚ)-1)*(n-2) := by exact_mod_cast c
  rw [e]
  linarith only [mul_nonneg (sq_nonneg l) h]

namespace Stage
include a

theorem row_zero (i : V) : ∑ j ∈ L, (X*ZL) i j = 0 := by
  have u : X*ZL*DL = X*ZL := by
    rw [mul_assoc,swap_l (keep_symm L) a.symZ a.lowZ]
  have v : X*ZL*J V = 0 := by
    rw [mul_assoc,swap_zero (show (J V)ᵀ = J V from rfl) a.symZ a.jz,mul_zero]
  have e := congrArg (fun A : Matrix V V ℚ => A i i) v
  change (X*ZL*J V) i i = 0 at e
  rw [sum_subset (subset_univ L) (fun j _ hj => right_zero L u i hj)]
  simpa only [Matrix.mul_apply,J_entry,mul_one] using e

theorem entry (ints : integral X) {i j : V} (hi : i ∉ L) (hj : j ∈ L)
    (n : ∑ z ∈ L, X i z = t) :
    ∃ k : ℤ, (X*ZL) i j = (#L:ℚ)*k - t*(r-1) := by
  obtain ⟨k,hk⟩ := ints.product ((ints.restrict L).diff (integral_keep L)) i j
  refine ⟨k,?_⟩
  have v : (X*P) i j = 0 := by
    calc
      _ = (DL*(X*P)) i j := by rw [a.dw]
      _ = 0 := by simp [keep_row,hi]
  have w : (X*(X*P)) i j = 0 := by
    have d : DL*(X*(X*P)) = X*(X*P) := by
      rw [a.reg.xp a.proj,← mul_assoc X P X,← mul_assoc,a.dw]
    calc
      _ = (DL*(X*(X*P))) i j := by rw [d]
      _ = 0 := by simp [keep_row,hi]
  rw [mul_sub,Matrix.sub_apply] at hk
  rw [centered,mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,cut_right _ _ i hj,n,
    peel,mul_sub,mul_sub,mul_sub,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,w,v,
    sub_zero,sub_zero,hk,mul_comm t]

theorem row_lower (ints : integral X) {i : V} (hi : i ∉ L)
    (n : ∑ z ∈ L, X i z = t) :
    (#L:ℚ)*((t*(r-1)-#L)*(2*(#L:ℚ)-t*(r-1))) ≤ ∑ j ∈ L, ((X*ZL) i j)^2 := by
  have f (j : V) (hj : j ∈ L) :
      (t*(r-1)-(#L:ℚ))*(2*(#L:ℚ)-t*(r-1)) +
        (3*(#L:ℚ)-2*(t*(r-1)))*(X*ZL) i j ≤ ((X*ZL) i j)^2 := by
    obtain ⟨k,e⟩ := a.entry ints hi hj n
    exact progression (t*(r-1)) #L _ k e
  have g := sum_le_sum f
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,a.row_zero,mul_zero,add_zero] at g

theorem variance (ints : integral X) (out : ∀ i ∈ T, i ∉ L)
    (rows : ∀ i ∈ T, ∑ j ∈ L, X i j = t) :
    (#T:ℚ)*((#L:ℚ)*((t*(r-1)-#L)*(2*(#L:ℚ)-t*(r-1)))) ≤
      (s:ℚ) * ((#L:ℚ)^2 * ((s:ℚ)+1) * (r-1-P.trace)) := by
  have f := sum_le_sum (s := T) fun i hi => a.row_lower ints (out i hi) (rows i hi)
  rw [sum_const,nsmul_eq_mul] at f
  rw [← a.energy]
  refine f.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun i _ _ => sum_nonneg fun j _ => sq_nonneg _)))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ L)
    fun j _ _ => sq_nonneg _

end Stage

#print axioms Stage.variance
end Bounds558.Trace
