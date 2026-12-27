import ErdosGraph3.BipartiteSix
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The square case (k,t) = (3,4)

In a potential extremal graph, B is the adjacency matrix on
13 vertices of degree twelve, and Y the incidence matrix between
the other 26 vertices and these 13. The shortfall after bordering
is E. No nonsquare assumption is made in the following argument.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

structure Panel (B E : Matrix V V ℚ) (Y : Matrix H V ℚ) : Prop where
  low : Fintype.card V = 13
  high : Fintype.card H = 26
  bs : Bᵀ = B
  es : Eᵀ = E
  bits : ∀ i j, B i j = 0 ∨ B i j = 1
  hits : ∀ i j, Y i j = 0 ∨ Y i j = 1
  deg : ∀ i, ∑ j, B i j = 4
  col : ∀ i, ∑ j, Y j i = 8
  hollow : ∀ i, E i i = 0
  zero : ∀ i, ∑ j, E i j = 0
  signed : ∀ i j, ∃ n : ℤ, E i j = n ∧ -1 ≤ n
  comm : B*E = E*B
  kernel : Y*E = 0
  gram : Yᵀ * Y + B*B + E = (9:ℚ) • (1 : Matrix V V ℚ) + (3:ℚ) • J V
  nontrivial : E ≠ 0

namespace Panel
variable (g : Panel B E Y)
include g

theorem swap (i j : V) : E j i = E i j :=
  congrArg (fun A : Matrix V V ℚ => A i j) g.es

theorem bs_eq (i j : V) : B j i = B i j :=
  congrArg (fun A : Matrix V V ℚ => A i j) g.bs

theorem bcol (i : V) : ∑ j, B j i = 4 := by
  simp_rw [g.bs_eq i, g.deg]

theorem diag (i : V) : (B*B) i i = 4 := by
  rw [Matrix.mul_apply,← g.deg i]
  exact sum_congr rfl fun j _ => by rw [g.bs_eq i]; rcases g.bits i j with h|h <;> simp [h]

theorem bj : B * J V = (4:ℚ) • J V := by
  ext i j
  simp [Matrix.mul_apply,g.deg]

theorem je : J V * E = 0 := by
  ext i j
  simp only [Matrix.mul_apply,Trace.J_entry,one_mul,Matrix.zero_apply]
  simp_rw [g.swap j,g.zero]

theorem action : B*B*E + E*E = (9:ℚ) • E := by
  have h := congrArg (fun A : Matrix V V ℚ => A * E) g.gram
  simp only [add_mul,Matrix.smul_mul,one_mul,g.je,smul_zero,add_zero] at h
  rw [Matrix.mul_assoc Yᵀ Y E,g.kernel,Matrix.mul_zero,zero_add] at h
  exact h

theorem bpos (i j : V) : 0 ≤ B i j := by rcases g.bits i j with h|h <;> simp [h]

theorem bbpos (i j : V) : 0 ≤ (B*B) i j := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (g.bpos _ _) (g.bpos _ _)

theorem row_norm (i : V) : ∑ j, E i j ^ 2 ≤ 12 := by
  have h : (B*B*E) i i + (E*E) i i = 0 := by
    rw [← Matrix.add_apply,g.action,Matrix.smul_apply,g.hollow,smul_zero]
  have r : ∑ j, (B*B) i j = 16 := by
    rw [show (∑ j, (B*B) i j) = (B*B*J V) i i by simp [Matrix.mul_apply]]
    rw [mul_assoc,g.bj,Matrix.mul_smul,g.bj]
    norm_num
  have m (j : V) (_ : j ∈ univ) :
      (if j = i then (4:ℚ) else 0) ≤ (B*B) i j + (B*B) i j * E j i := by
    by_cases e : j = i
    · subst j; simp [g.diag,g.hollow]
    obtain ⟨a,ha,pa⟩ := g.signed j i
    rw [if_neg e,ha,← mul_one_add]
    exact mul_nonneg (g.bbpos _ _) (by exact_mod_cast (show (0:ℤ) ≤ 1+a by omega))
  have w := sum_le_sum m
  rw [sum_ite_eq',if_pos (mem_univ _),sum_add_distrib,r,← Matrix.mul_apply] at w
  rw [show (E*E) i i = ∑ j, E i j ^ 2 by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [sq,g.swap i]] at h
  linarith only [h,w]

end Panel

#print axioms Panel.row_norm
end Bounds558.Thirteen
