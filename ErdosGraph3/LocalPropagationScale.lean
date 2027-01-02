import ErdosGraph3.LocalPropagationTrace

/-!
# A finite recurrence for increasing the test order

Take a vertex with a largest non-neighbourhood. The greedy
bound forces this set to be large, and the same local edge
requirement holds there with one fewer vertex.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

theorem step (p q : ℕ) (l : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ H p q m ≤ H (p+1) q n ∧
      n ≤ 2*H (p+1) q n*m := by
  let k := H (p+1) q n
  by_cases h : n ≤ k
  · refine ⟨n,l,le_rfl,(H_le _ _ _).trans h,?_⟩
    change _ ≤ 2*k*n
    exact Nat.le_mul_of_pos_left _ (by omega)
  have r : k < n := lt_of_not_ge h
  obtain ⟨G,g,t⟩ := H_witness r
  have j : Dense G univ (p+1) q := by
    intro A _ i
    rw [card_edges];exact g _ i
  obtain ⟨x,i,b⟩ := exists_max_image univ (deg Gᶜ univ)
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,l⟩,mem_univ _⟩)
  let m := deg Gᶜ univ x
  have v : n ≤ k*(m+1) := by
    have u : Limited (Gᶜ)ᶜ univ k := by rwa [compl_compl]
    simpa only [card_univ,Fintype.card_fin] using greedy (p := m+1) u
      (fun y a => Nat.lt_succ_of_le (b y a))
  have a : 1 ≤ m := by
    by_contra! f
    rw [show m=0 by omega,zero_add,mul_one] at v
    exact h v
  have d : near Gᶜ univ x ⊆ univ := subset_univ _
  have f : m ≤ n := by simpa only [card_univ,Fintype.card_fin] using card_le_card d
  refine ⟨m,a,f,on_subset (t.restrict d) (shrink j i),v.trans ?_⟩
  change k*(m+1) ≤ 2*k*m
  linarith only [Nat.mul_le_mul_left k a]

#print axioms step
end Bounds667.Propagation
