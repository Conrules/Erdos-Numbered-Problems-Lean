import ErdosGraph3.CubeRealize

/-!
# Four-cycles in an edge rule are coordinate squares

Starting at a common endpoint, two distinct neighbors must
toggle different bits. These bits are forced in the reverse
order on the other half of the cycle.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ} {H : Graph n}

theorem squareFree_thin (h : H ≤ cube n) (q : SquareFree univ (edgeRule H)) :
    Bounds552.Thin H := by
  intro x y a b ne xa ya xb yb
  obtain ⟨w,rfl⟩ := (vec n).surjective x
  obtain ⟨i,rfl⟩ := cube_adj_iff.mp (h xa)
  obtain ⟨j,rfl⟩ := cube_adj_iff.mp (h xb)
  by_contra t
  have ij : i ≠ j := by rintro rfl; contradiction
  obtain ⟨k,u⟩ := cube_adj_iff.mp (h ya.symm)
  obtain ⟨l,v⟩ := cube_adj_iff.mp (h yb.symm)
  have ik : i ≠ k := by
    rintro rfl
    rw [toggle_twice] at u
    exact ne u.symm
  have e : toggle k (toggle i w) = toggle l (toggle j w) :=
    (vec n).injective (u.symm.trans v)
  have z : l = i := by
    by_contra r
    have m : i ∈ toggle k (toggle i w) ↔ i ∈ toggle l (toggle j w) := by rw [e]
    rw [toggle_other ik,mem_toggle_self,toggle_other (Ne.symm r),toggle_other ij] at m
    tauto
  subst l
  have r : k = j := toggle_injective (toggle i w) (congrArg (vec n)
    (e.trans (toggle_comm i j w)))
  subst k
  have d : edgeRule H i (toggle j w) = 1 := edge_iff.mpr (by rw [← v]; exact yb.symm)
  have b : edgeRule H j (toggle i w) = 1 := edge_iff.mpr (by rw [← u]; exact ya.symm)
  exact q.any (edge_blind H) (mem_univ _) (mem_univ _) ij w
    (edge_iff.mpr xa) d (edge_iff.mpr xb) b

theorem squareFree_iff (h : H ≤ cube n) :
    SquareFree univ (edgeRule H) ↔ ¬cycleGraph 4 ⊑ H :=
  ⟨fun q => (squareFree_thin h q).no_cycle,edge_square_free⟩

theorem realize_free {g : Rules (Fin n)} (c : Blind univ g) (q : SquareFree univ g) :
    ¬cycleGraph 4 ⊑ realize c := by
  rw [← squareFree_iff (realize_sub c),realize_rule]
  exact q

#print axioms squareFree_iff
#print axioms realize_free
end Bounds86
