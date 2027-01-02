import ErdosGraph3.LocalGirthAverage

/-!
# Small isolated pieces under a cap at order p

A failure of the forest property can be grown to a set with
no incident edges to the rest of S. Its order stays below p,
even without a minimum degree assumption.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

/-- No edge inside S connects A to its complement. -/
def Isolated (G : SimpleGraph V) (S A : Finset V) :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ S → G.Adj x y → y ∈ A

lemma grow_isolated {A : Finset V} (h : Limit G p (p-1)) (i : A ⊆ S)
    (j : A.Nonempty) (l : #A ≤ p) (b : #A ≤ #(edges G A)) :
    ∃ T ⊆ S, A ⊆ T ∧ #T < p ∧ Isolated G S T := by
  have a : #A < p := by
    by_contra! v
    have w := h A (by omega)
    have t := card_pos.mpr j
    omega
  by_cases u : Isolated G S A
  · exact ⟨A,i,le_refl _,a,u⟩
  unfold Isolated at u
  push Not at u
  obtain ⟨x,y,m,n,e,r⟩ := u
  have v := increase m r e.symm
  obtain ⟨T,g,d,f,k⟩ := grow_isolated h (insert_subset n i) (insert_nonempty _ _)
    (by rw [card_insert_of_notMem r];omega) (by rw [card_insert_of_notMem r];omega)
  exact ⟨T,g,(subset_insert _ _).trans d,f,k⟩
termination_by p - #A
decreasing_by rw [card_insert_of_notMem r]; omega

theorem isolate (h : Limit G p (p-1)) (u : ¬ Sparse G S p) :
    ∃ T ⊆ S, T.Nonempty ∧ #T < p ∧ Isolated G S T := by
  unfold Sparse at u
  push Not at u
  obtain ⟨A,i,j,l,b⟩ := u
  obtain ⟨T,t,d,v,f⟩ := grow_isolated h i j l b
  exact ⟨T,t,j.mono d,v,f⟩

theorem separation (h : Limit G p (p-1))
    (u : ∀ T ⊆ S, T.Nonempty → #T < p → ¬ Isolated G S T) : Sparse G S p := by
  by_contra v
  obtain ⟨T,i,j,l,t⟩ := isolate h v
  exact u T i j l t
#print axioms grow_isolated
#print axioms isolate
#print axioms separation
end Bounds667.Growth
