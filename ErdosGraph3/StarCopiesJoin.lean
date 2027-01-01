import ErdosGraph3.StarCopiesBlock

/-!
# Returning a merge to the original leaf law

For disjoint sublists take the right one from a fresh independent
draw. This produces exactly the original product law, and each
of the lower gates restricts to the corresponding sublist.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

def bad (μ : Law V) (F : I → X → V → ℝ) (E : Finset I) (b a : ℝ) :=
  fail μ (block F E) (gate μ F E b) a

def mass (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ) (E : Finset I) (b a : ℝ) :=
  pr (productLaw S) (bad μ F E b a)

omit [Fintype I] [Fintype X] [Fintype V] in
lemma glue (g : Disjoint E D) (F : I → X → V → ℝ) (x y : I → X) :
    block F (E ∪ D) (Graph.refresh D x y) = join (block F E) (block F D) (x,y) := by
  funext w
  rw [block,prod_union g,join]
  congr 1
  · apply prod_congr rfl
    intro i h
    rw [Graph.refresh,if_neg (disjoint_left.mp g h)]
  apply prod_congr rfl
  intro i h
  rw [Graph.refresh,if_pos h]

omit [Fintype I] [Fintype X] in
lemma match_gate (g : Disjoint E D) (x y : I → X)
    (h : gate μ F (E ∪ D) b (Graph.refresh D x y)) :
    both (gate μ F E b) (gate μ F D b) (x,y) := by
  constructor
  · intro i l
    have m := h i (mem_union_left _ l)
    rw [Graph.refresh,if_neg (disjoint_left.mp g l)] at m
    exact m
  intro i l
  have m := h i (mem_union_right _ l)
  rw [Graph.refresh,if_pos l] at m
  exact m

lemma pull (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ) (g : Disjoint E D)
    (h : a ≤ c) (b : ℝ) :
    mass μ S F (E ∪ D) b c ≤ pr ((productLaw S).prod (productLaw S))
      (fail μ (join (block F E) (block F D)) (both (gate μ F E b) (gate μ F D b)) a) := by
  have k : mass μ S F (E ∪ D) b c = pr ((productLaw S).prod (productLaw S))
      (fun s => bad μ F (E ∪ D) b c (Graph.refresh D s.1 s.2)) := by
    rw [mass,event,event,split]
    exact (Graph.resample S D (fun x => ind (bad μ F (E ∪ D) b c x))).symm
  rw [k]
  apply avg_mono _ (fun _ => zero_le_one)
  rintro ⟨x,y⟩ ⟨j,l⟩
  refine ⟨match_gate g x y j,?_⟩
  unfold z at l
  rw [glue g] at l
  exact lt_of_lt_of_le l (sub_le_sub_left h 1)


#print axioms glue
#print axioms pull
end Bounds562.Star.Copies
