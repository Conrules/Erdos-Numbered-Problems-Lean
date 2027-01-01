import ErdosGraph3.LocalDensityBook

/-!
# Lower bounds for H

Pass to a graph attaining H, even when the guarantee equals n.
The bounds apply on intervals of local edge parameters.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem extremal (e : r+q = p.choose 2) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), Limit G p r ∧ Limited Gᶜ univ (H p q n) := by
  rcases lt_or_ge (H p q n) n with l|l
  · obtain ⟨G,h,g⟩ := H_witness l
    refine ⟨Gᶜ, (local_iff e).mp ?_,?_⟩
    · rwa [compl_compl]
    rwa [compl_compl]
  refine ⟨⊥,?_,fun S i _ => (card_le_card i).trans (by simpa)⟩
  intro S _
  have a : edges ⊥ S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro E j
    obtain ⟨x,_,y,_,f,_⟩ := edge_rep j
    exact f
  simp [a]

theorem degree_lower (v : r < p) (e : r+q = (p+1).choose 2) (n : ℕ) :
    n ≤ H (p+1) q n * p := by
  obtain ⟨G,h,g⟩ := extremal e n
  simpa only [card_univ,Fintype.card_fin] using greedy g (fun x _ => h.degree v univ x)

theorem book_lower (v : r ≤ 2*p) (e : r+q = (p+2).choose 2) (n : ℕ) :
    n ≤ H (p+2) q n * (H (p+2) q n*p+1) := by
  obtain ⟨G,h,g⟩ := extremal e n
  simpa only [card_univ,Fintype.card_fin] using book_size (h.book v univ) g

theorem log_lower (v : r ≤ 2*p) (e : r+q = (p+2).choose 2) (a : 1 ≤ p) (l : 1 ≤ n) :
    n * (log (H (p+2) q n) - log 3) ≤ p * (H (p+2) q n:ℝ)^2 := by
  obtain ⟨G,h,g⟩ := extremal e n
  simpa only [card_univ,Fintype.card_fin] using log_order (h.book v univ) g a (H_pos l)
#print axioms extremal
#print axioms degree_lower
#print axioms book_lower
#print axioms log_lower
end Bounds667
