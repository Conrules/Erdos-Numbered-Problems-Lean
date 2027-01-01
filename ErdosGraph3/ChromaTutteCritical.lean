import ErdosGraph3.ChromaTutteMissing
import ErdosGraph3.ChromaRamseyDensity

/-!
# Applying the separator estimate to a critical core

A critical core of chromatic number k+1 and order k+1+t
misses at most t(t+1) edges. The same estimate also applies
to a graph with the analogous minimum degree condition.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

lemma links_eq (G : SimpleGraph V) :
    links G univ univ = ∑ x, G.degree x := by
  apply sum_congr rfl
  intro x _
  rw [←card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

theorem dense (h : ¬G.Colorable k) (w : Fintype.card V = k+1+t)
    (g : ∀ x, k ≤ G.degree x) :
    Fintype.card V * (k+t) ≤ 2 * #G.edgeFinset + 2*t*(t+1) := by
  let _ : DecidableRel Gᶜ.Adj := fun _ _ => Classical.propDecidable _
  have l : Capped Gᶜ t := by
    intro x T
    have u : T.filter (Gᶜ.Adj x) ⊆ Gᶜ.neighborFinset x := by
      intro y i
      rw [mem_neighborFinset]
      exact (mem_filter.mp i).2
    have q := card_le_card u
    rw [card_neighborFinset_eq_degree,degree_compl] at q
    have := g x
    omega
  have u := missing h w l
  rw [links_eq] at u
  rw [←sum_degrees_eq_twice_card_edges]
  refine le_trans ?_ (Nat.add_le_add_left u _)
  rw [←sum_add_distrib]
  have v (x : V) (_i : x ∈ (univ : Finset V)) :
      k+t ≤ G.degree x + Gᶜ.degree x := by
    rw [degree_compl]
    omega
  simpa using sum_le_sum v

omit [Fintype V] in
lemma uncolourable (h : Critical G S k) : ¬ (G.induce (S : Set V)).Colorable k := by
  rintro ⟨C⟩
  apply h.1
  refine ⟨fun x => if i : x ∈ S then (C ⟨x,i⟩).val else 0,?_,?_⟩
  · intro x i
    simp only [dif_pos i]
    exact (C ⟨x,i⟩).isLt
  intro x i y j e
  simp only [dif_pos i,dif_pos j]
  exact fun a => C.valid (show (G.induce (S : Set V)).Adj ⟨x,i⟩ ⟨y,j⟩ from e) (Fin.ext a)

omit [Fintype V] in
theorem near_complete (h : Critical G S k) (w : #S = k+1+t) :
    #S * (k+t) ≤ 2 * mass G S + 2*t*(t+1) := by
  have v (x : (S : Set V)) : k ≤ (G.induce (S : Set V)).degree x := by
    rw [local_degree]
    exact h.degree x.property
  simpa [mass] using! dense (uncolourable h) (by simpa using w) v

#print axioms links_eq
#print axioms dense
#print axioms uncolourable
#print axioms near_complete
end Bounds87.Separator
