import ErdosGraph3.StarCubicFifty

/-!
# Twenty possible component orders for a graph on 384 vertices

This is a list of necessary conditions. The argument does
not establish existence for any of the listed orders.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


def options : Finset ℕ :=
  {4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 30,
   32, 36, 40, 42, 48, 56, 60, 64}

lemma options_card : #options = 20 := by decide

variable (h : Near G 19 3)
include h

theorem options_mem (i : V) : #(cell G i) ∈ options := by
  have a := sizes h _ (mem_image_of_mem (cell G) (mem_univ i))
  have b := Nat.even_iff.mp (even_cell h i)
  have p (n : ℕ) (pr : n.Prime) (v : 10 < n) : ¬ n ∣ #(cell G i) :=
    fun d => (not_le_of_gt v) (factors h pr d)
  have q (s n : ℕ) (pr : n.Prime) (v : 10 < n) (d : n ∣ s) :
      #(cell G i) ≠ s := fun e => p n pr v (by rwa [e])
  have t22 := q 22 11 (by decide) (by decide) (by decide)
  have t26 := q 26 13 (by decide) (by decide) (by decide)
  have t34 := q 34 17 (by decide) (by decide) (by decide)
  have t38 := q 38 19 (by decide) (by decide) (by decide)
  have t44 := q 44 11 (by decide) (by decide) (by decide)
  have t46 := q 46 23 (by decide) (by decide) (by decide)
  have t52 := q 52 13 (by decide) (by decide) (by decide)
  have t58 := q 58 29 (by decide) (by decide) (by decide)
  have t62 := q 62 31 (by decide) (by decide) (by decide)
  have w := no50 h i
  have v := no54 h i
  simp only [options,mem_insert,mem_singleton]
  omega

theorem constraints :
    Even #(parts G) ∧ 6 ≤ #(parts G) ∧ #(parts G) ≤ 96 ∧
    ∀ S ∈ parts G, #S ∈ options ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  obtain ⟨r,t⟩ := parity h
  refine ⟨⟨3+r,by omega⟩,(range_parts h).1,(range_parts h).2,?_⟩
  intro S a
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  exact ⟨options_mem h i,fun x u y v e =>
    separated h e ((in_cell.mp u).symm.trans (in_cell.mp v))⟩

omit h in
theorem order384 (g : Thin G) (n : Fintype.card V = 384) (d : ∀ x, 20 ≤ G.degree x) :
    Near G 19 3 ∧ Even #(parts G) ∧ 6 ≤ #(parts G) ∧ #(parts G) ≤ 96 ∧
    (∀ S ∈ parts G, #S ∈ options ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
    (#(parts G) = 6 → ∀ i, #(cell G i) = 64 ∧ ∀ j ∉ cell G i, hit G (cell G i) j = 4) := by
  have b : Near G 19 3 := regular g n (by decide) d
  obtain ⟨a,t,u,v⟩ := constraints b
  exact ⟨b,a,t,u,v,six b⟩
end Lift

#print axioms Lift.options_card
#print axioms Lift.options_mem
#print axioms Lift.constraints
#print axioms Lift.order384
end Bounds552.Cubic
