import ErdosGraph3.BipartiteParameter
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Projection of symmetric difference tables

Retain the first coordinate of the group elements under an
additive splitting K = L x J. A difference in L can arise
from at most |J| differences in K. Symmetry is preserved, so
the projected table again yields an undirected colouring.
-/

noncomputable section
namespace Bounds558
open Finset
open scoped Classical

def Design (K : Type) [AddCommGroup K] [DecidableEq K] [Fintype K] (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (H : I → I → K),
    Fintype.card I = r * Fintype.card K ∧ Table H r

variable {K L J I : Type} [AddCommGroup K] [DecidableEq K]
  [AddCommGroup L] [DecidableEq L] [AddCommGroup J] [Fintype J] [Fintype I]
  {r k N : ℕ} {H : I → I → K}

theorem Table.project (h : Table H r) (e : K ≃+ L × J) :
    Table (fun i j => (e (H i j)).1) (r * Fintype.card J) := by
  refine ⟨fun i j => by rw [h.symm i j],?_⟩
  intro i j ne b
  let T (v : J) := univ.filter (fun u => H i u - H j u = e.symm (b,v))
  have sub : (univ.filter fun u => (e (H i u)).1 - (e (H j u)).1 = b) ⊆
      univ.biUnion T := by
    intro x hx
    have f := (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨(e (H i x - H j x)).2,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext (by rw [map_sub,Prod.fst_sub]; exact f) rfl
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : J, r := sum_le_sum fun v _ => h.limit i j ne (e.symm (b,v))
    _ = _ := by simp [Nat.mul_comm]

variable [Fintype K] [Fintype L]

theorem Design.project (d : Design K r) (e : K ≃+ L × J) :
    Design L (r * Fintype.card J) := by
  obtain ⟨I,_,H,sz,h⟩ := d
  refine ⟨I,_,_,?_,h.project e⟩
  rw [sz,Fintype.card_congr e.toEquiv,Fintype.card_prod,mul_comm (Fintype.card L),mul_assoc]

theorem Design.bound (d : Design K r) (sz : Fintype.card K = k)
    (h : Forces k 2 (r+1) N) : r*k^2+1 ≤ N := by
  obtain ⟨I,_,H,size,t⟩ := d
  have a := t.lower sz h
  rw [size,sz,mul_assoc,← sq] at a
  exact a

#print axioms Design.project
#print axioms Design.bound
end Bounds558
