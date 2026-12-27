import ErdosGraph3.BipartitePanel

/-!
# Minors of a symmetric residual of rank at most three

A vanishing off-diagonal entry forces the two corresponding
rows to be proportional whenever they are nonzero. Also,
four indices joined in every pair by entries of magnitude
one give a nonsingular principal minor.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

theorem rank_projector (p : Projector E P) : P.trace = (E.rank:ℚ) := by
  have u : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← toLin'_mul,p.proj]
  have z : P.trace = (P.rank:ℚ) := P.trace_toLin'_eq.symm.trans
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr u).trace
  rw [z]
  obtain ⟨A,a⟩ := p.through
  have r : P.rank = E.rank := le_antisymm (by rw [a]; exact rank_mul_le_left _ _)
    (by rw [← p.left]; exact rank_mul_le_left _ _)
  rw [r]

omit [DecidableEq V] in
theorem minor_zero {n : ℕ} (f : Fin n → V) (h : E.rank < n) :
    (E.submatrix f f).det = 0 := by
  by_contra non
  have a := E.rank_submatrix_le f f
  rw [rank_of_det_ne_zero non,Fintype.card_fin] at a
  exact h.not_ge a

def tri (a b c : ℚ) := a^2+b^2+c^2-2*a*b-2*a*c-2*b*c

theorem det_four (A : Matrix (Fin 4) (Fin 4) ℚ) (s : Aᵀ = A)
    (d : ∀ i, A i i = 0) :
    A.det = tri (A 0 1*A 2 3) (A 0 2*A 1 3) (A 0 3*A 1 2) := by
  have e (i j : Fin 4) : A j i = A i j :=
    congrArg (fun B : Matrix (Fin 4) (Fin 4) ℚ => B i j) s
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  simp only [show Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 by rfl,
    show Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 by rfl,
    show Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 by rfl,
    show Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 by rfl,
    show Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 by rfl,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 by rfl,
    show Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 by rfl,
    show Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 by rfl,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 by rfl,
    show Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 by rfl,
    show Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 by rfl,
    show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 by rfl,
    show Fin.succ (0 : Fin 3) = 1 by rfl,
    show Fin.succ (1 : Fin 3) = 2 by rfl,
    show Fin.succ (2 : Fin 3) = 3 by rfl]
  norm_num only [show (0:Fin 4).val = 0 by rfl,show (1:Fin 4).val = 1 by rfl,show (2:Fin 4).val = 2 by rfl,show (3:Fin 4).val = 3 by rfl]
  simp only [d,e 0 1,e 0 2,e 0 3,e 1 2,e 1 3,e 2 3]
  unfold tri
  ring

theorem tri_nonzero {a b c : ℚ} (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) :
    tri a b c ≠ 0 := by
  have f (x : ℚ) (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
    have e : (x-1)*(x+1) = 0 := by linarith only [hx]
    rcases mul_eq_zero.mp e with z|z <;> [left;right] <;> linarith only [z]
  rcases f _ ha with rfl|rfl <;> rcases f _ hb with rfl|rfl <;>
    rcases f _ hc with rfl|rfl <;> norm_num [tri]

namespace Panel
variable (g : Panel B E Y)
include g

theorem triangle (h : E.rank ≤ 2) (e : E i j ≠ 0) (a : E i k ≠ 0) :
    E j k = 0 := by
  have w := minor_zero ![i,j,k] (E := E) (by omega)
  rw [det_fin_three] at w
  simp [g.hollow] at w
  rw [g.swap i k,g.swap i j,g.swap j k] at w
  have q : 2 * E i j * E i k * E j k = 0 := by linarith only [w]
  exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) e) a)

theorem four (h : E.rank ≤ 3) (i j k z : V) :
    tri (E i j*E k z) (E i k*E j z) (E i z*E j k) = 0 := by
  let f : Fin 4 → V := ![i,j,k,z]
  have a : (E.submatrix f f)ᵀ = E.submatrix f f := by
    ext i j
    exact g.swap (f i) (f j)
  exact (det_four _ a (fun i => g.hollow (f i))).symm.trans
    (minor_zero f (by omega))

theorem cross (h : E.rank ≤ 3) (a : E i j = 0) (k z : V) :
    E i k * E j z = E i z * E j k := by
  have q := g.four h i j k z
  rw [a,zero_mul] at q
  unfold tri at q
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [q] :
    (E i k * E j z - E i z * E j k)^2 = 0))

end Panel
#print axioms Panel.cross
end Bounds558.Thirteen
