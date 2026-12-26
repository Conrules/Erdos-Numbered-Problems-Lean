import ErdosGraph3.StarMatrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A common eigenbasis without a separate principal eigenspace

Once the adjacency matrix has been adjusted on the constants, it
satisfies B B + D = m I. A single orthonormal eigenbasis for B now
gives all the mixed moments we need. Use a maximum coordinate of
each eigenvector to bound the corresponding eigenvalue of D.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {B D U : Matrix V V ℝ} {f g : V → ℝ} {m : ℝ}

def Acts (B U : Matrix V V ℝ) (f : V → ℝ) :=
  ∀ j, B *ᵥ U.col j = f j • U.col j

omit [DecidableEq V] in
theorem Acts.mul (b : Acts B U f) (d : Acts D U g) :
    Acts (B*D) U (fun j => f j * g j) := by
  intro j
  rw [← mulVec_mulVec,d j,mulVec_smul,b j,smul_smul,mul_comm (g j)]

theorem Acts.partner (b : Acts B U f) (e : B*B+D = m • (1 : Matrix V V ℝ)) :
    Acts D U (fun j => m - (f j)^2) := by
  intro j
  have u := eq_sub_of_add_eq' e
  rw [u,sub_mulVec,smul_mulVec,one_mulVec,(b.mul b) j,sub_smul,pow_two]

theorem Acts.trace (b : Acts B U f) (u : U * star U = 1) (v : star U * U = 1) :
    B.trace = ∑ j, f j := by
  have h : B * U = U * diagonal f := by
    ext i j
    have a := congrFun (b j) i
    rw [mul_diagonal]
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (f j)] using! a
  calc
    _ = (star U * (B * U)).trace := by
      rw [trace_mul_comm,Matrix.mul_assoc,u,Matrix.mul_one]
    _ = (diagonal f).trace := by rw [h,← Matrix.mul_assoc,v,Matrix.one_mul]
    _ = _ := by simp [Matrix.trace]

theorem column_ne (v : star U * U = 1) (j : V) : U.col j ≠ 0 := by
  intro z
  have h : (star U * U) j j = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro i _
    have t : U i j = 0 := congrFun z i
    rw [t,mul_zero]
  rw [v,Matrix.one_apply_eq] at h
  exact one_ne_zero h

omit [DecidableEq V] in
theorem radius {H : SimpleGraph V} [DecidableRel H.Adj] {r : ℕ} {w : V → ℝ} {z : ℝ}
    (reg : ∀ x, H.degree x = r) (nz : w ≠ 0) (e : M H *ᵥ w = z • w) : |z| ≤ r := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨x,_,mx⟩ := exists_max_image univ (fun j => |w j|) ⟨i,mem_univ _⟩
  have p : 0 < |w x| := lt_of_lt_of_le (abs_pos.mpr hi) (mx i (mem_univ _))
  have a := congrFun e x
  rw [M,H.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at a
  apply le_of_mul_le_mul_right _ p
  rw [← abs_mul,← a]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,reg] using
    sum_le_sum (s := H.neighborFinset x) (fun i _ => mx i (mem_univ _))

theorem eigenbasis (b : B.IsHermitian) :
    ∃ U : Matrix V V ℝ, ∃ f : V → ℝ, Acts B U f ∧ U * star U = 1 ∧ star U * U = 1 := by
  refine ⟨b.eigenvectorUnitary.val,b.eigenvalues,?_,b.eigenvectorUnitary.property.2,
    b.eigenvectorUnitary.property.1⟩
  intro i
  rw [b.eigenvectorUnitary_col_eq]
  exact b.mulVec_eigenvectorBasis i

#print axioms Acts.trace
#print axioms eigenbasis
end Bounds552
