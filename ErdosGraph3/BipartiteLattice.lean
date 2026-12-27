import ErdosGraph3.BipartiteLow

/-!
# Integral lower bound on the error in the third moment

The entries of the high-by-low rectangle of 2XU−qU have the
form 2(n−tr/l) with n integral. The restriction of every such
row has sum zero. The consecutive integers 3,4 give a useful
bound when t is slightly smaller than 4k.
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

def lossMatrix (L : Finset V) (X P : Matrix V V ℚ) (c q : ℚ) :=
  (2:ℚ) • (X * middle L X P c) - q • middle L X P c

local notation "U" => middle L X P c

theorem lattice_gap (a v : ℚ) (n : ℤ) (e : v = 2*(n-a)) :
    4*(a-3)*(4-a) + 2*(7-2*a)*v ≤ v^2 := by
  have b : (0:ℤ) ≤ (n-3)*(n-4) := by
    rcases le_or_gt n 3 with h|h <;> nlinarith
  have h : (0:ℚ) ≤ ((n:ℚ)-3)*(n-4) := by exact_mod_cast b
  rw [e]
  linarith only [h]

namespace Stage
variable (a : Stage X E P s d t r L)
include a

theorem zero_right (h : c*l = r) (q : ℚ) : lossMatrix L X P c q * M = 0 := by
  have v : U * M = 0 := by
    rw [middle,sub_mul,a.rm,Matrix.smul_mul,a.rim.mm,smul_smul,h,sub_self]
  rw [lossMatrix,sub_mul,Matrix.smul_mul,Matrix.smul_mul,mul_assoc,v,
    mul_zero,smul_zero,smul_zero,sub_zero]

theorem loss_sum (h : c*l = r) (q : ℚ) (i : V) :
    ∑ j ∈ L, lossMatrix L X P c q i j = 0 := by
  obtain ⟨j,hj⟩ := card_pos.mp a.present
  rw [← cut_right L _ i hj,a.zero_right h,Matrix.zero_apply]

theorem loss_spread (c q : ℚ) (ints : integral X)
    {i j : V} (hi : i ∉ L) (hj : j ∈ L) (n : ∑ z ∈ L, X i z = t) :
    ∃ k : ℤ, lossMatrix L X P c q i j = 2*(k-t*c) := by
  obtain ⟨k,hk⟩ := ints.product (ints.restrict L) i j
  refine ⟨k,?_⟩
  have v : (W) i j = 0 := by
    calc
      _ = (keep L * W) i j := by rw [a.dw]
      _ = 0 := by simp [keep_row,hi]
  have w : (X*W) i j = 0 := by
    have d : keep L * (X*W) = X*W := by
      rw [a.reg.xp a.proj,← mul_assoc X P X,← mul_assoc,a.dw]
    calc
      _ = (keep L * (X*W)) i j := by rw [d]
      _ = 0 := by simp [keep_row,hi]
  have z : middle L X P c i j = 0 := by simp [middle,v,cut,hi]
  rw [lossMatrix,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,z,smul_zero,
    sub_zero,smul_eq_mul,middle,mul_sub,mul_sub,Matrix.mul_smul,Matrix.sub_apply,
    Matrix.sub_apply,hk,w,sub_zero,Matrix.smul_apply,cut_right L X i hj,n,smul_eq_mul,mul_comm c t]

theorem loss_row (h : c*l = r) (q : ℚ) (ints : integral X)
    {i : V} (hi : i ∉ L) (n : ∑ z ∈ L, X i z = t) :
    l * (4*(t*c-3)*(4-t*c)) ≤ ∑ j ∈ L, (lossMatrix L X P c q i j)^2 := by
  have f (j : V) (hj : j ∈ L) : 4*(t*c-3)*(4-t*c) +
      2*(7-2*(t*c)) * lossMatrix L X P c q i j ≤ (lossMatrix L X P c q i j)^2 := by
    obtain ⟨k,e⟩ := a.loss_spread c q ints hi hj n
    exact lattice_gap (t*c) _ k e
  have u := sum_le_sum f
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,
    a.loss_sum h,mul_zero,add_zero] at u

theorem lattice {T : Finset V} (h : c*l = r) (q : ℚ) (ints : integral X)
    (out : ∀ i ∈ T, i ∉ L) (rows : ∀ i ∈ T, ∑ j ∈ L, X i j = t) :
    (#T:ℚ) * (l * (4*(t*c-3)*(4-t*c))) ≤
      ((lossMatrix L X P c q)ᵀ * lossMatrix L X P c q).trace := by
  have u := sum_le_sum fun i hi => a.loss_row h q ints (out i hi) (rows i hi)
  rw [sum_const,nsmul_eq_mul] at u
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,← sq]
  rw [sum_comm]
  refine u.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun i _ _ => sum_nonneg fun j _ => sq_nonneg _)))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ L)
    fun j _ _ => sq_nonneg _

end Stage
#print axioms Stage.lattice
end Bounds558.Trace
