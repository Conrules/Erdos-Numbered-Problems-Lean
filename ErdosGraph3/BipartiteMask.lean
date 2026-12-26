import ErdosGraph3.BipartiteRestricted

/-!
# Restricting operators to a coordinate block

D is the diagonal projection to a set L, M is the all-ones
matrix on L. Multiplication by D on the left keeps just the
rows in L. A matrix in that block killed by M has zero sums.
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

def keep (L : Finset V) : Matrix V V ℚ := Matrix.diagonal fun i => if i ∈ L then 1 else 0

theorem keep_row (L : Finset V) (X : Matrix V V ℚ) (i j : V) :
    (keep L * X) i j = if i ∈ L then X i j else 0 := by
  simp [keep,diagonal_mul,ite_mul]

theorem supported (h : ∀ i ∉ L, ∀ j, X i j = 0) : keep L * X = X := by
  ext i j
  rw [keep_row]
  split
  · rfl
  · exact (h i (by assumption) j).symm

theorem keep_cut (L : Finset V) (X : Matrix V V ℚ) :
    keep L * cut L X = cut L X :=
  supported fun i u _ => by simp [cut,u]

omit [Fintype V] in
theorem keep_symm (L : Finset V) : (keep L)ᵀ = keep L := by
  simp [keep]

theorem keep_id (L : Finset V) : keep L * keep L = keep L := by
  apply supported
  intro i n j
  by_cases a : i = j
  · subst j; simp [keep,n]
  simp [keep,a]

theorem keep_trace (L : Finset V) : (keep L).trace = #L := by
  have a : univ.filter (fun i => i ∈ L) = L := by ext; simp
  simp only [keep,Matrix.trace,diag_diagonal,← sum_filter,a,sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq V] in
theorem swap_zero (p : Xᵀ = X) (q : Yᵀ = Y) (h : X*Y = 0) : Y*X = 0 := by
  have u := congrArg Matrix.transpose h
  rwa [transpose_mul,p,q,transpose_zero] at u

omit [DecidableEq V] in
theorem swap_l (p : Xᵀ = X) (q : Yᵀ = Y) (h : X*Y = Y) : Y*X = Y := by
  have u := congrArg Matrix.transpose h
  rwa [transpose_mul,p,q] at u

theorem clean_sum (pos : 0 < #L) (k : keep L * Z = Z) (c : cut L (J V) * Z = 0) :
    J V * Z = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  ext x y
  have a (j : V) (_ : j ∈ univ) : J V x j * Z j y = cut L (J V) i j * Z j y := by
    by_cases u : j ∈ L
    · simp [cut,hi,u]
    have e : Z j y = 0 := by
      calc
        _ = (keep L * Z) j y := by rw [k]
        _ = 0 := by simp [keep_row,u]
    rw [e,mul_zero,mul_zero]
  rw [Matrix.mul_apply,sum_congr rfl a,← Matrix.mul_apply,c,Matrix.zero_apply,Matrix.zero_apply]

theorem cut_right (L : Finset V) (X : Matrix V V ℚ) (i : V) {j : V} (hj : j ∈ L) :
    (X * cut L (J V)) i j = ∑ k ∈ L, X i k := by
  have a : univ.filter (fun k => k ∈ L) = L := by ext; simp
  simp only [Matrix.mul_apply,cut,Matrix.of_apply,J_entry,hj,and_true,
    mul_ite,mul_one,mul_zero,← sum_filter,a]

theorem right_zero (L : Finset V) (h : Z * keep L = Z)
    (i : V) {j : V} (hj : j ∉ L) : Z i j = 0 := by
  calc
    _ = (Z*keep L) i j := by rw [h]
    _ = 0 := by simp [keep,mul_diagonal,hj]

#print axioms clean_sum
end Bounds558.Trace
