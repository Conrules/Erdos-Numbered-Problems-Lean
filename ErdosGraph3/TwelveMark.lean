import ErdosGraph3.TwelveCopies

/-!
# Moving a unique incorrect edge to any of twelve positions

Specifying the position of a sole error gives twelve disjoint
subsets of the labelled copies. The row and column transpositions
used below are involutions.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d : ℕ}

abbrev Cell := R × J

def wrong (c : V → V → I) (τ : V → I) (z : Lab V) (p : Cell) :=
  paint c z p ≠ L (τ (z.1 p.1)) (τ (z.2 p.2))

def Only (c : V → V → I) (τ : V → I) (z : Lab V) (p : Cell) :=
  ∀ a, wrong c τ z a ↔ a = p

def move (p : Cell) (z : Lab V) : Lab V :=
  (z.1 ∘ Equiv.swap 0 p.1,z.2 ∘ Equiv.swap 0 p.2)

def turn (p a : Cell) : Cell :=
  (Equiv.swap 0 p.1 a.1,Equiv.swap 0 p.2 a.2)

theorem move_twice (p : Cell) (z : Lab V) : move p (move p z) = z := by
  apply Prod.ext <;> funext i <;> simp [move]

theorem turn_twice (p a : Cell) : turn p (turn p a) = a := by simp [turn]

theorem turn_inj (p : Cell) : Function.Injective (turn p) :=
  Function.LeftInverse.injective (turn_twice p)

theorem Rainbow.move {z : Lab V} (h : Rainbow c z) (p : Cell) :
    Rainbow c (move p z) := by
  refine ⟨fun _ _ => h.off _ _,?_⟩
  exact h.distinct.comp (turn_inj p)

theorem Only.move {τ : V → I} {z : Lab V} (h : Only c τ z (0,0)) (p : Cell) :
    Only c τ (move p z) p := by
  intro a
  change wrong c τ z (turn p a) ↔ _
  rw [h,← (turn_inj p).eq_iff (a := a) (b := p)]
  simp [turn]

variable [Fintype V]
variable {A : Finset V} {τ : V → I}

def marked (c : V → V → I) (A : Finset V) (τ : V → I) (p : Cell) :=
  {z ∈ copies c A | Only c τ z p}

theorem mark_shift (p : Cell) :
    #(marked c A τ (0,0)) ≤ #(marked c A τ p) := by
  refine by_injection _ _ (move p) (Function.LeftInverse.injective (move_twice p)) ?_
  intro z hz
  obtain ⟨hC,h⟩ := mem_filter.mp hz
  obtain ⟨hr,ha,hb⟩ := in_copies.mp hC
  exact mem_filter.mpr ⟨in_copies.mpr ⟨hr.move p,fun _ => ha _,fun _ => hb _⟩,h.move p⟩

theorem all_marks (c : V → V → I) (A : Finset V) (τ : V → I) :
    12*#(marked c A τ (0,0)) ≤ #(copies c A) := by
  have h : ((univ : Finset Cell) : Set Cell).PairwiseDisjoint (marked c A τ) := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro z hp hq
    have hs := (mem_filter.mp hp).2
    have ht := (mem_filter.mp hq).2
    exact ne ((ht p).mp ((hs p).mpr rfl))
  have hm := sum_le_sum (s := univ) fun p _ => mark_shift (c := c) (A := A) (τ := τ) p
  rw [← card_biUnion h,sum_const,smul_eq_mul,card_univ] at hm
  rw [show Fintype.card Cell = 12 by decide] at hm
  refine hm.trans (card_le_card ?_)
  intro z hz
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp hp).1

#print axioms all_marks
end Bounds811.Twelve
