import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Two-colour Ramsey numbers and clique bounds

The threshold uses copies of complete graphs as in
Formal Conjectures, problems 1029 and 1030. We work on
subsets with upper bounds m,n on clique sizes in the two
colours. Thus the corresponding targets are m+1,n+1.
-/

noncomputable section
namespace RamseyGaps
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

/-- The first size forcing a red k-clique or a blue l-clique. -/
def R (k l : ℕ) : ℕ :=
  sInf {N | ∀ G : SimpleGraph (Fin N),
    completeGraph (Fin k) ⊑ G ∨ completeGraph (Fin l) ⊑ Gᶜ}

def diag (k : ℕ) := R k k

def Limited (G : SimpleGraph V) (S : Finset V) (m : ℕ) :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → G.IsClique (T : Set V) → #T ≤ m

def Avoid (G : SimpleGraph V) (S : Finset V) (m n : ℕ) :=
  Limited G S m ∧ Limited Gᶜ S n

lemma Limited.restrict (g : Limited G S m) (e : T ⊆ S) : Limited G T m :=
  fun _ b => g (b.trans e)

lemma Avoid.restrict (g : Avoid G S m n) (e : T ⊆ S) : Avoid G T m n :=
  ⟨g.1.restrict e,g.2.restrict e⟩

lemma Avoid.flip (g : Avoid G S m n) : Avoid Gᶜ S n m :=
  ⟨g.2,by rw [compl_compl];exact g.1⟩

lemma Limited.pos (g : Limited G S m) (e : x ∈ S) : 0 < m := by
  have t := g (singleton_subset_iff.mpr e) (by simp)
  rw [card_singleton] at t
  exact t

lemma Limited.drop (g : Limited G S (m+1)) (e : T ⊆ S) (i : x ∈ S)
    (a : ∀ y ∈ T, G.Adj x y) : Limited G T m := by
  intro B b c
  have h : x ∉ B := fun z => G.irrefl (a x (b z))
  have f : G.IsClique (↑(insert x B) : Set V) := by
    rw [coe_insert]
    exact c.insert fun y j _ => a y (b j)
  have t := g (insert_subset i (b.trans e)) f
  rwa [card_insert_of_notMem h,Nat.succ_le_succ_iff] at t

lemma limited_iff [Fintype V] : Limited G univ m ↔ G.CliqueFree (m+1) := by
  constructor
  · intro g T c
    have h := g (subset_univ _) c.isClique
    rw [c.card_eq] at h
    omega
  intro g T _ c
  by_contra! h
  exact (g.mono h) T ⟨c,rfl⟩
#print axioms Avoid.flip
#print axioms Limited.drop
#print axioms limited_iff
end RamseyGaps
