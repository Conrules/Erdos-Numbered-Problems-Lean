import ErdosGraph3.GapLocalCliques

/-!
# The graph defined by the red pairs

An assignment that is good on the full domain gives
a graph in which neither colour contains a forbidden
complete subgraph.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {P Q E : Finset V} {S T : Finset (Finset V)}
  {m n k N b d : ℕ} {a z : ℝ}

def red (T : Finset (Finset V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x,y} ∈ T
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [pair_comm];exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pair_rep (h : E ∈ Q.powersetCard 2) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ E = {x,y} := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  obtain ⟨x,y,u,rfl⟩ := card_eq_two.mp c
  exact ⟨x,s (by simp),y,s (by simp),u,rfl⟩

lemma both (g : T ∈ good (cliques P k) (P.powersetCard 2))
    (i : Q ⊆ P) (e : #Q = k) :
    ¬Q.powersetCard 2 ⊆ T ∧ ¬Disjoint (Q.powersetCard 2) T := by
  refine (mem_good.mp g).2 _ (mem_image.mpr
    ⟨Q,mem_powersetCard.mpr ⟨i,e⟩,rfl⟩) ?_
  intro E j
  obtain ⟨s,h⟩ := mem_powersetCard.mp j
  exact mem_powersetCard.mpr ⟨s.trans i,h⟩

theorem avoids [Fintype V]
    (g : T ∈ good (cliques univ (k+1)) (univ.powersetCard 2)) :
    Avoid (red T) univ k k := by
  rw [Avoid,limited_iff,limited_iff]
  constructor
  · intro Q q
    apply (both g (subset_univ Q) q.card_eq).1
    intro E i
    obtain ⟨x,a,y,b,c,rfl⟩ := pair_rep i
    exact (q.isClique a b c).2
  intro Q q
  apply (both g (subset_univ Q) q.card_eq).2
  apply disjoint_left.mpr
  intro E i t
  obtain ⟨x,a,y,b,c,rfl⟩ := pair_rep i
  exact (q.isClique a b c).2 ⟨c,t⟩
#print axioms both
#print axioms avoids
end RamseyGaps.Local
