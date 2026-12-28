import ErdosGraph3.CubeDenseExact

/-!
# A local orientation with no transitive triangle

Use a directed graph on W. Out-neighbors of a vertex form an
independent set, as do in-neighbors. For each arc i → j the two
out-neighborhoods and the in-neighborhood of j are disjoint.
This gives a direct equality analysis without invoking a graph
stability theorem.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {V : Type*} {W : Finset V} {D : V → Finset V} {d : ℕ} {i j k : V}

def incoming (W : Finset V) (D : V → Finset V) (i : V) :=
  W.filter fun j => i ∈ D j

@[simp] theorem mem_in : j ∈ incoming W D i ↔ j ∈ W ∧ i ∈ D j := mem_filter

structure System (W : Finset V) (D : V → Finset V) (d : ℕ) : Prop where
  inside : ∀ i ∈ W, D i ⊆ W
  size : ∀ i ∈ W, d ≤ (D i).card
  noReverse : ∀ i ∈ W, ∀ j ∈ D i, i ∉ D j
  separate : ∀ i ∈ W, ∀ j ∈ D i, Disjoint (D i) (D j)

namespace System
variable (h : System W D d)
include h

theorem noBack (hi : i ∈ W) : Disjoint (D i) (incoming W D i) :=
  disjoint_left.mpr fun j hj e => h.noReverse i hi j hj (mem_in.mp e).2

theorem missTarget (hi : i ∈ W) (a : j ∈ D i) :
    Disjoint (D i) (incoming W D j) :=
  disjoint_left.mpr fun k hk e => disjoint_left.mp (h.separate i hi k hk) a (mem_in.mp e).2

theorem missSource (_hi : i ∈ W) (a : j ∈ D i) :
    Disjoint (incoming W D i) (incoming W D j) := by
  refine disjoint_left.mpr ?_
  intro k u v
  obtain ⟨e,b⟩ := mem_in.mp u
  exact disjoint_left.mp (h.separate k e i b) (mem_in.mp v).2 a

theorem three (hi : i ∈ W) (a : j ∈ D i) :
    (D i).card + (D j).card + (incoming W D j).card ≤ W.card := by
  have hj := h.inside i hi a
  have r := disjoint_union_left.mpr ⟨h.missTarget hi a,h.noBack hj⟩
  rw [← card_union_of_disjoint (h.separate i hi j a),← card_union_of_disjoint r]
  exact card_le_card (union_subset (union_subset (h.inside i hi) (h.inside j hj))
    (filter_subset _ _))

theorem indegree (small : W.card ≤ 3*d) (hj : j ∈ W) :
    (incoming W D j).card ≤ d := by
  rcases (incoming W D j).eq_empty_or_nonempty with z|⟨i,t⟩
  · simp [z]
  obtain ⟨u,v⟩ := mem_in.mp t
  have b := h.three u v
  have x := h.size i u
  have y := h.size j hj
  omega

theorem mass : ∑ i ∈ W, (D i).card = ∑ j ∈ W, (incoming W D j).card := by
  have b (i : V) (hi : i ∈ W) : (D i).card = ∑ j ∈ W, if j ∈ D i then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,filter_mem_eq_inter,inter_eq_right.mpr
      (h.inside i hi)]
  rw [sum_congr rfl b,sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,incoming]

theorem balanced (small : W.card ≤ 3*d) :
    (∀ i ∈ W, (D i).card = d) ∧ (∀ i ∈ W, (incoming W D i).card = d) := by
  have u := sum_le_sum h.size
  have v := sum_le_sum (fun j hj => h.indegree small hj)
  rw [h.mass] at u
  have c := u.antisymm v
  exact ⟨fun i hi => ((sum_eq_sum_iff_of_le h.size).mp (c.trans h.mass.symm) i hi).symm,
    (sum_eq_sum_iff_of_le (fun j hj => h.indegree small hj)).mp c.symm⟩

end System

end Rigid

#print axioms Rigid.System.three
#print axioms Rigid.System.indegree
#print axioms Rigid.System.balanced
end Bounds86
