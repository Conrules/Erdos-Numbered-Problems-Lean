import ErdosGraph3.BipartiteCriterion

/-!
# Restriction to a regular block

The block L below carries all rows and columns of the
shortfall matrix E. Mask both X and J to L. The resulting
two matrices meet the hypotheses of the rank criterion.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}
variable {r : ℚ} {M : Matrix V V ℚ}

variable {L : Finset V}

def cut (L : Finset V) (X : Matrix V V ℚ) : Matrix V V ℚ :=
  Matrix.of fun x y => if x ∈ L ∧ y ∈ L then X x y else 0

omit [Fintype V] in
theorem cut_symm (L : Finset V) (h : Xᵀ = X) : (cut L X)ᵀ = cut L X := by
  ext x y
  have a : X y x = X x y := congrArg (fun A : Matrix V V ℚ => A x y) h
  simp [cut,a,and_comm]

theorem cut_sum (l : ∀ i ∈ L, ∑ j ∈ L, X i j = r) :
    cut L X * cut L (J V) = r • cut L (J V) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases u : i ∈ L
  · by_cases v : j ∈ L
    · have p (z : V) (_ : z ∈ univ) :
          cut L X i z * cut L (J V) z j = if z ∈ L then X i z else 0 := by
        by_cases w : z ∈ L <;> simp [cut,u,v,w]
      rw [sum_congr rfl p,← sum_filter]
      simpa [cut,u,v] using l i u
    · simp [cut,v]
  · simp [cut,u]

theorem cut_effect (supp : ∀ i ∉ L, ∀ j, E i j = 0)
    (supp' : ∀ i ∉ L, ∀ j, (X*E) i j = 0) : cut L X * E = X * E := by
  ext i j
  by_cases u : i ∈ L
  · rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases a : k ∈ L
    · simp [cut,u,a]
    simp [supp k a]
  · rw [supp' i u,Matrix.mul_apply]
    simp [cut,u]

theorem Regular.restrict (h : Regular X E s d t)
    (supp : ∀ i ∉ L, ∀ j, E i j = 0)
    (empty : ∀ i ∈ L, X i i = 0) (bits : ∀ i ∈ L, ∀ j ∈ L, X i j ^ 2 = X i j)
    (deg : ∀ i ∈ L, ∑ j ∈ L, X i j = r) :
    Rim X E (cut L X) (cut L (J V)) (#L : ℚ) r := by
  have ms : (J V)ᵀ = J V := rfl
  have u := cut_symm L h.symm
  have f : univ.filter (fun i => i ∈ L) = L := by ext; simp
  refine ⟨u,cut_symm L ms,?_,?_,cut_sum deg,cut_sum ?_,?_,cut_effect supp ?_,?_⟩
  · refine sum_eq_zero fun i _ => ?_
    change cut L X i i = 0
    by_cases a : i ∈ L
    · simp [cut,a,empty i a]
    simp [cut,a]
  · simp only [Matrix.trace,Matrix.diag_apply,cut,Matrix.of_apply,and_self,J_entry,
      ← sum_filter,f,sum_const,nsmul_eq_mul,mul_one]
  · intro i _
    simp
  · have g (i : V) (_ : i ∈ univ) :
        ∑ j, cut L X i j ^ 2 = if i ∈ L then r else 0 := by
      by_cases a : i ∈ L
      · have p (j : V) (_ : j ∈ univ) :
            cut L X i j ^ 2 = if j ∈ L then X i j else 0 := by
          by_cases b : j ∈ L
          · simpa only [cut,Matrix.of_apply,a,b,and_self,if_true] using bits i a j b
          simp [cut,b]
        rw [sum_congr rfl p,← sum_filter,f,deg i a,if_pos a]
      simp [cut,a]
    rw [sum_sq u,sum_congr rfl g,← sum_filter,f,sum_const,nsmul_eq_mul]
  · have c : X*E = E*X := by
      rw [eq_sub_of_add_eq' h.square,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,
        Matrix.smul_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,h.jx,h.xj,mul_assoc]
    intro i ni j
    rw [c,Matrix.mul_apply]
    simp [supp i ni]
  · have c : J V * E = 0 := by
      have a := congrArg Matrix.transpose h.ej
      rwa [transpose_mul,h.symmetric,ms,transpose_zero] at a
    refine (cut_effect (X := J V) supp ?_).trans c
    intro i _ j
    rw [c,Matrix.zero_apply]

#print axioms Regular.restrict
end Bounds558.Trace
