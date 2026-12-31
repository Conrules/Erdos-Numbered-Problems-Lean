import ErdosGraph3.FanPathBalance

/-!
# A three-square fan with ten edges on eight vertices

The main coefficients below are (3−√3)/2 in general and
(3−√3)/(2√2) in the bipartite case. Both count all vertices.
The finite error term is 41 n √(√n) + 2592 n.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

open Real
variable {n m r p : ℕ} {A B C e : ℝ}

lemma trimmed_free (no : ¬fan ⊑ G) (t : ℕ) : ¬fan ⊑ trim G t :=
  fun r => no (r.trans (IsContained.of_le (trim_le G t)))

lemma trimmed_parts (p : G.IsBipartite) (t : ℕ) : (trim G t).IsBipartite := by
  obtain ⟨A,b⟩ := bipartition p
  exact (show (trim G t).IsBipartiteWith A (Aᶜ : Finset V) from
    ⟨b.disjoint,fun _ _ r => b.mem_of_adj r.1⟩).isBipartite

theorem ordinary (no : ¬fan ⊑ G) :
    (G.edgeSet.ncard:ℝ) ≤ (3-√3)/2*Fintype.card V*√(Fintype.card V) +
      error (Fintype.card V) :=
  untrim no main_range.2.le
    (trimmed_bound (tidy _ (level_large _)) (trimmed_free no _))

theorem bipartite (no : ¬fan ⊑ G) (p : G.IsBipartite) :
    (G.edgeSet.ncard:ℝ) ≤ (3-√3)/(2*√2)*Fintype.card V*√(Fintype.card V) +
      error (Fintype.card V) := by
  rw [show (3-√3)/(2*√2) = main/√2 by unfold main; ring]
  have h : main/√2 ≤ 23/36 := by
    have q : 1 ≤ √2 := by
      nlinarith [sqrt_nonneg 2,sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
    exact (div_le_self main_range.1.le q).trans main_range.2.le
  exact untrim no h (trimmed_bipartite (tidy _ (level_large _))
    (trimmed_free no _) (trimmed_parts p _))

theorem fan_upper (n : ℕ) :
    (extremalNumber n fan:ℝ) ≤ (3-√3)/2*n*√(n:ℝ) + 41*n*√(√(n:ℝ)) + 2592*n := by
  obtain ⟨J,f,h⟩ := maximal_free n (H := fan) (by rw [fan_size]; decide)
  rw [← h,add_assoc]
  simpa only [Fintype.card_fin,error] using ordinary (G := J) f

#print axioms ordinary
#print axioms bipartite
#print axioms fan_upper
end Bounds766.Fan
