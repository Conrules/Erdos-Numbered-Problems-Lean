import ErdosGraph3.SplitCubicMarked
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

/-!
# Families of marks of equal size

Every two subsets with the same number of marks are related by
a permutation. A simultaneous permutation of inputs and marks
preserves the product of half-sums and half-differences.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

def family (J : Finset I) := (univ : Finset I).powersetCard J.card

omit [DecidableEq I] in
theorem family_size (J : Finset I) :
    (family J).card = (Fintype.card I).choose J.card := by
  rw [family,card_powersetCard,card_univ]

theorem matching {D J : Finset I} (h : D ∈ family J) :
    ∃ p : Equiv.Perm I, ∀ i, p i ∈ D ↔ i ∈ J := by
  have eq := (mem_powersetCard.mp h).2
  let e : {i // i ∈ J} ≃ {i // i ∈ D} := Fintype.equivOfCardEq (by simpa using eq.symm)
  exact ⟨e.extendSubtype,fun i => ⟨fun k => by_contra fun u => e.extendSubtype_not_mem i u k,
    e.extendSubtype_mem i⟩⟩

omit [Fintype I] [DecidableEq I] in
def reorder {H : Type} (p : Equiv.Perm I) : Equiv.Perm (I → H) where
  toFun u i := u (p.symm i)
  invFun u i := u (p i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

omit [Fintype I] [DecidableEq I] in
theorem apply_move {H : Type} (p : Equiv.Perm I) (u : I → H) (i : I) :
    reorder p u (p i) = u i := by simp [reorder]

omit [DecidableEq I] in
theorem products {H : Type} (p : Equiv.Perm I) (u : I → H) (f : H → ℝ) :
    ∏ i, f (reorder p u i) = ∏ i, f (u i) := by
  symm
  exact Fintype.prod_equiv p _ _ fun i => by rw [apply_move]

theorem marks_move {D J : Finset I} {p : Equiv.Perm I} (h : ∀ i, p i ∈ D ↔ i ∈ J)
    {H : Type} (u : I → H) (f : H → ℝ) :
    ∏ i, part D i (f (reorder p u i)) = ∏ i, part J i (f (u i)) := by
  symm
  exact Fintype.prod_equiv p _ _ fun i => by simp only [apply_move,part,h]

omit [Fintype Y] in
theorem col_reindex (p : Equiv.Perm X) (u : ∀ i, μ (p i) = μ i)
    {U V : X → Y → ℝ} (v : ∀ i, U (p i) = V i) :
    col μ ν U = col μ ν V := by
  ext j k
  simp only [col,Matrix.mul_apply,transpose_apply,op,operator,of_apply,half]
  symm
  exact Fintype.sum_equiv p _ _ fun i => by rw [u,v]

#print axioms col_reindex
#print axioms family_size
#print axioms matching
#print axioms products
#print axioms marks_move
end Bounds562.Cubic
