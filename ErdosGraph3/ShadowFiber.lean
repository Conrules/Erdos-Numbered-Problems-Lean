import ErdosGraph3.ShadowMate
import ErdosGraph3.RainbowSquareCells

/-!
# Six ordered pairs per triple

The fibres of the completion map are exactly the off-diagonal
squares of the individual triples.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

def completePair (H : Finset (Finset V)) (p : V × V) : Finset V :=
  {p.1,p.2,mate H p.1 p.2}

lemma complete_of (h : BES H) (k : Linear H) (p : e ∈ H)
    (s : x ∈ e) (t : y ∈ e) (q : x ≠ y) :
    (graph H).Adj x y ∧ completePair H (x,y) = e := by
  obtain ⟨z,m,d⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x,y} : Finset V) < #e by rw [h.size p]; exact Nat.lt_succ_of_le card_le_two)
  simp only [mem_insert,mem_singleton,not_or] at d
  have r : ({x,y,z} : Finset V) = e := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · rw [h.size p]
      exact (card_eq_three.mpr ⟨x,y,z,q,Ne.symm d.1,Ne.symm d.2,rfl⟩).ge
  have u : Tr H x y z := ⟨q,Ne.symm d.1,Ne.symm d.2,r.symm ▸ p⟩
  exact ⟨u.edge,by simpa only [completePair,u.mate_eq k] using r⟩

variable [Fintype V]

lemma fiber (h : BES H) (k : Linear H) (p : e ∈ H) :
    {a ∈ cells (graph H).Adj univ univ | completePair H a = e} = e.offDiag := by
  ext ⟨x,y⟩
  simp only [mem_filter,mem_cells,mem_univ,true_and,mem_offDiag]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨by simp [completePair],by simp [completePair],m.ne⟩
  · rintro ⟨u,v,q⟩
    exact complete_of h k p u v q

theorem ordered_count (h : BES H) (k : Linear H) :
    #(cells (graph H).Adj univ univ) = 6*#H := by
  have m : (cells (graph H).Adj univ univ : Set (V × V)).MapsTo (completePair H) H := by
    rintro ⟨x,y⟩ a
    exact (covered (mem_cells.mp a).2.2).mem
  rw [card_eq_sum_card_fiberwise m]
  calc
    _ = ∑ _ ∈ H, 6 := sum_congr rfl fun e p => by rw [fiber h k p,offDiag_card,h.size p]
    _ = _ := by simp [mul_comm]

#print axioms complete_of
#print axioms fiber
#print axioms ordered_count
end Bounds1178
