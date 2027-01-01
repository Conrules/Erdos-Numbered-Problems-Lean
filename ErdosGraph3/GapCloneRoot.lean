import ErdosGraph3.GapCloneCheck

/-!
# Obtaining the old red clique

The ordinary disjoint union bound makes the Ramsey
number strictly increasing in either positive target
when the other is at least two. A graph one short of
the threshold must therefore have the required clique.
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

lemma two (k : ℕ) : k < R (k+1) 2 := by
  let G : SimpleGraph (Fin k) := ⊤
  have a : Avoid G univ k 1 := by
    constructor
    · intro T _ _
      simpa using card_le_univ T
    intro T _ h
    refine card_le_one.mpr fun _ i _ j => ?_
    by_contra e
    exact (h i j e).2 e
  simpa using a.small

lemma increment (k m : ℕ) : R (k+1) (m+1) + k ≤ R (k+1) (m+2) := by
  have v := Blocks.join k m 1
  change R (k+1) (m+1) + R (k+1) 2 ≤ R (k+1) (m+2)+1 at v
  have w := two k
  omega

lemma root (l : 0 < m) (p : 0 < k) {G : SimpleGraph (Fin (R (k+1) (m+1) - 1))}
    (g : Avoid G univ k m) : ∃ z : Fin k ↪ Fin (R (k+1) (m+1) - 1), Root G z := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have j := increment m a
  rw [Blocks.swap m a,Blocks.swap m (a+1)] at j
  have i : ¬ Limited G univ a := by
    intro v
    have w := (show Avoid G univ a m from ⟨v,g.2⟩).small
    rw [card_univ,Fintype.card_fin] at w
    change R (a+1+1) (m+1) - 1 < R (a+1) (m+1) at w
    omega
  rw [limited_iff,not_cliqueFree_iff_top_isContained] at i
  obtain ⟨t⟩ := i
  exact ⟨t.toEmbedding,fun _ _ e => t.toHom.map_rel' e⟩

#print axioms two
#print axioms increment
#print axioms root
end RamseyGaps.Clone
