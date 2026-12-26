import ErdosGraph3.StarRotation
import ErdosGraph3.StarTotalTrace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Integral matrices for rotations of a two-factor
-/

noncomputable section
namespace Bounds552.Two
open Matrix SimpleGraph Equiv
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {p : Perm V} {L : ℕ}

abbrev adj (H : SimpleGraph V) [DecidableRel H.Adj] := H.adjMatrix ℤ
def ones (V : Type) : ZMat V := Matrix.of fun _ _ => 1
abbrev pm (p : Perm V) := p.permMatrix ℤ

def steps (p : Perm V) : Steps (ZMat V) where
  p := pm p
  q := pm (p⁻¹)
  pq := by rw [pm,pm,← permMatrix_mul,inv_mul_cancel,permMatrix_one]
  qp := by rw [pm,pm,← permMatrix_mul,mul_inv_cancel,permMatrix_one]

theorem pm_pow (p : Perm V) (n : ℕ) : pm (p^n) = (pm p)^n := by
  induction n with
  | zero => simp [pm]
  | succ n ih =>
    rw [pow_succ',show pm (p*p^n) = pm (p^n)*pm p from permMatrix_mul _ _,ih,pow_succ]

theorem w_pm (p : Perm V) (n : ℕ) :
    (steps p).w n = pm (p^n) + pm ((p^n)⁻¹) := by
  change (pm p)^n + (pm p⁻¹)^n = _
  rw [← pm_pow,← pm_pow,inv_pow]

theorem step_period (h : p^L = 1) : (steps p).p^L = 1 := by
  change (pm p)^L = 1
  rw [← pm_pow,h,pm,permMatrix_one]

omit [Fintype V] in
theorem pm_apply (p : Perm V) (x y : V) : pm p x y = if y = p x then 1 else 0 := by
  simp only [pm,Perm.permMatrix,PEquiv.toMatrix_toPEquiv_apply,Pi.single_apply]

theorem rotate_matrix (e : Rotation H p) : adj H = (steps p).w 1 := by
  rw [w_pm,pow_one]
  ext x y
  simp only [adj,adjMatrix_apply,e.1,Matrix.add_apply,pm_apply]
  change _ = (if y = p x then 1 else 0) + (if y = p.symm x then 1 else 0)
  by_cases u : y = p x
  · simp [u,e.2 x]
  · simp [u]

theorem pm_left (p : Perm V) (A : ZMat V) (x y : V) : (pm p * A) x y = A (p x) y := by
  rw [pm,Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem pm_right (p : Perm V) (A : ZMat V) (x y : V) : (A * pm p) x y = A x (p.symm y) := by
  rw [pm,Perm.permMatrix,PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem ones_step (p : Perm V) : ones V * (steps p).p = ones V := by
  ext x y
  exact pm_right p _ x y

theorem ones_comm (p : Perm V) : Commute (ones V) ((steps p).w 1) := by
  have a (q : Perm V) : Commute (ones V) (pm q) := by
    show ones V * pm q = pm q * ones V
    ext x y
    rw [pm_left,pm_right]
    rfl
  rw [w_pm]
  exact (a _).add_right (a _)

#print axioms rotate_matrix
end Bounds552.Two
