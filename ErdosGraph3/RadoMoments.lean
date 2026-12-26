import ErdosGraph3.RadoLoss
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Degree-weighted averaging in the directed Ramsey problem

Deleting a vertex and its neighbourhood removes all the degree deficits
there. Over all choices of the vertex, a given y is deleted d(y)+1
times. Keeping this exact multiplicity in the induction produces a
negative second moment. This allows the mean shortfall to enter both
sides of the bound, even without assuming regularity.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}

def shortfall (G : V → V → Prop) (k : ℕ) (s : Finset V) (x : V) := 2*k - degree G x s

theorem Limited.shortfall_add (h : Limited G k s) (x : V) :
    degree G x s + shortfall G k s x = 2*k := Nat.add_sub_of_le (h.degree_le x)

theorem Limited.partial_deficit (h : Limited G k s) (t : Finset V) :
    (∑ y ∈ t, shortfall G k s y) + edges G t s = 2*k* #t := by
  have r := sum_congr (s₁ := t) rfl (fun x _ => h.shortfall_add x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm #t] at r
  rw [add_comm]
  exact r

theorem Limited.total (h : Limited G k s) :
    ∑ y ∈ s, shortfall G k s y = deficit G k s :=
  Nat.add_right_cancel ((h.partial_deficit s).trans h.deficit_sum.symm)

theorem removed_sum (G : V → V → Prop) (s : Finset V) (f : V → ℕ) :
    ∑ x ∈ s, ∑ y ∈ s \ leftOver G x s, f y =
    ∑ y ∈ s, (degree G y s + 1) * f y := by
  have h : ∀ x, s \ leftOver G x s = s.filter (fun y => y = x ∨ Touch G y x) := by
    intro x
    ext y
    simp only [leftOver,mem_sdiff,mem_erase,in_rim,mem_filter]
    constructor
    · rintro ⟨ys,z⟩
      exact ⟨ys,or_iff_not_imp_left.mpr fun ne => (Classical.byContradiction fun no =>
        z ⟨⟨ne,ys⟩,fun t => no t.2.symm⟩)⟩
    · rintro ⟨ys,rfl|e⟩
      · exact ⟨ys,fun z => z.1.1 rfl⟩
      · exact ⟨ys,fun z => z.2 ⟨ys,e.symm⟩⟩
  simp_rw [h,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  have e : {x ∈ s | y = x ∨ Touch G y x} = insert y (rim G y s) := by
    ext x
    simp only [mem_insert,in_rim,mem_filter]
    constructor
    · rintro ⟨xs,rfl|u⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨xs,u⟩
    · rintro (rfl|⟨xs,u⟩)
      · exact ⟨hy,Or.inl rfl⟩
      · exact ⟨xs,Or.inr u⟩
  have yn : y ∉ rim G y s := fun z => (in_rim.mp z).2.1 rfl
  rw [e,card_insert_of_notMem yn,degree]

theorem Limited.delete_at (h : Limited G (k+1) s) {x : V} (hx : x ∈ s) :
    deficit G (k+1) s + 2* #s ≤ deficit G k (leftOver G x s) +
      8*(k+1)+2 + 2*(k+1)*shortfall G (k+1) s x +
      ∑ y ∈ s \ leftOver G x s, shortfall G (k+1) s y := by
  let t := leftOver G x s
  have pt : (∑ y ∈ s \ t, shortfall G (k+1) s y) +
      ∑ y ∈ t, shortfall G (k+1) s y = deficit G (k+1) s :=
    (sum_sdiff (left_sub G x s)).trans h.total
  have mono : edges G t (rim G x s) + edges G t t ≤ edges G t s := by
    dsimp only [t]
    rw [← edges_union G (rim_disjoint G x s),rim_left]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (erase_subset ..))
  have cut := h.two_cuts x (Subset.refl (leftOver G x s)) (h.shortfall_add x)
  linarith only [pt,mono,cut,h.partial_deficit t,(h.left hx).deficit_sum,
    h.shortfall_add x,left_card G hx]

theorem Limited.second_moment (h : Limited G k s) :
    (∑ x ∈ s, ∑ y ∈ s \ leftOver G x s, shortfall G k s y) +
    (∑ y ∈ s, shortfall G k s y ^ 2) = (2*k+1)*deficit G k s := by
  rw [removed_sum,← h.total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  linarith only [congrArg (fun z => z * shortfall G k s y) (h.shortfall_add y)]

#print axioms Limited.delete_at
#print axioms Limited.second_moment
end Bounds112
