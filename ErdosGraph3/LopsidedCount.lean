import ErdosGraph3.LopsidedSwitch

/-!
# An injection controlling a single failure

Recover both the original colouring and the replacement choices.
This gives the lopsided conditional probability bound after clearing
the finite counting denominators.
-/

noncomputable section
namespace RamseyGaps.Lopsided
open Finset Real
open scoped Classical

variable {V : Type} {S T U X Y : Finset V} {A B : Event V}
  {F G H : Finset (Event V)} {b d k n r : ℕ} {p q : ℝ}

def failing (S : Finset V) (G : Finset (Event V)) (A : Event V) :=
  (good S G).filter (Occurs A)

theorem encoding (w : A.1 ⊆ S) (G : Finset (Event V)) :
    #(failing S G A)*2^(#A.1) ≤ #(good S (far G A)) := by
  rw [←card_powerset,←card_product]
  apply card_le_card_of_injOn (fun t => change A t.1 t.2)
  · intro t i
    obtain ⟨a,b⟩ := mem_product.mp i
    obtain ⟨c,d⟩ := mem_filter.mp a
    exact switches w c d (mem_powerset.mp b)
  intro t i x j e
  obtain ⟨a,b⟩ := mem_product.mp i
  obtain ⟨c,d⟩ := mem_product.mp j
  have g := recover (mem_powerset.mp b) (mem_powerset.mp d)
    (mem_filter.mp a).2 (mem_filter.mp c).2 e
  exact Prod.ext g.1 g.2

def mass (S : Finset V) (G : Finset (Event V)) : ℝ := #(good S G)

lemma mass_nn (S : Finset V) (G : Finset (Event V)) : 0 ≤ mass S G := by
  unfold mass
  positivity

lemma adding (S : Finset V) (G : Finset (Event V)) (A : Event V) :
    mass S G = (↑(#(failing S G A)):ℝ) + mass S (insert A G) := by
  have g : (good S G).filter (fun T => ¬ Occurs A T) = good S (insert A G) := by
    ext T
    simp only [mem_filter,mem_good,forall_mem_insert]
    tauto
  unfold mass failing
  rw [←g,←Nat.cast_add,card_filter_add_card_filter_not]

lemma loss (w : A.1 ⊆ S) (G : Finset (Event V)) :
    (mass S G - mass S (insert A G))*2^(#A.1) ≤ mass S (far G A) := by
  rw [adding S G A,add_sub_cancel_right,mass]
  exact_mod_cast encoding w G

#print axioms encoding
#print axioms loss
end RamseyGaps.Lopsided
