import ErdosGraph3.RadoMoments
import ErdosGraph3.RadoPrivate

/-!
# Integer averaging for small directed Ramsey numbers

For each root x let b be its shortfall and z the total shortfall in
its closed neighbourhood. Their sums satisfy two exact identities.
One can therefore choose a root satisfying any fixed nonnegative
linear combination of the two comparisons below. This reduction
will let the kernel use only integer arithmetic in the finite table.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}

theorem edges_even (G : V → V → Prop) (s : Finset V) : Even (edges G s s) := by
  induction s using Finset.induction_on with
  | empty => simp [edges]
  | @insert x s hx ih =>
    have d : Disjoint ({x} : Finset V) s := disjoint_singleton_left.mpr hx
    have e : edges G {x} {x} = 0 := by simp [edges,degree,rim,Touch]
    have t : edges G ({x} ∪ s) ({x} ∪ s) =
        edges G {x} ({x} ∪ s) + edges G s ({x} ∪ s) := sum_union d
    rw [← singleton_union,t,edges_union G d,edges_union G d,e,zero_add,← add_assoc]
    rw [edges_comm G s {x}]
    exact (Even.add_self _).add ih

theorem deficit_even (G : V → V → Prop) (k : ℕ) (s : Finset V) :
    Even (deficit G k s) := by
  unfold deficit
  by_cases p : edges G s s ≤ 2*k* #s
  · exact (Nat.even_sub p).mpr (iff_of_true ((even_two_mul k).mul_right _) (edges_even G s))
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge p)]
    exact Even.zero

def removed (G : V → V → Prop) (k : ℕ) (s : Finset V) (x : V) :=
  ∑ y ∈ s \ leftOver G x s, shortfall G k s y

theorem Limited.root_balance (h : Limited G k s) (hs : 0 < #s) (p q : ℕ) :
    ∃ x ∈ s,
      p*(#s * shortfall G k s x + removed G k s x) + q*deficit G k s ≤
      p*(deficit G k s + shortfall G k s x * (degree G x s + 1)) +
        q*(#s * shortfall G k s x) := by
  apply exists_le_of_sum_le (card_pos.mp hs)
  have t : ∑ x ∈ s, removed G k s x =
      ∑ x ∈ s, shortfall G k s x * (degree G x s + 1) := by
    unfold removed
    rw [removed_sum]
    exact sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,
      sum_add_distrib,t,← mul_sum,h.total,sum_add_distrib,← mul_sum,
      sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← mul_sum,h.total]
  exact le_of_eq (by ring)

#print axioms Limited.root_balance
#print axioms deficit_even
end Bounds112
