import ErdosGraph3.BipartiteMomentAverage
import ErdosGraph3.BalancedSecondRaw

/-!
# A one-colour bound by counting stars

The neighbourhood matrix has no all-one rectangle. Order the
leaves of each star to put the bound in factorial form.
-/

noncomputable section
namespace Bounds558.Moment
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {n k r t s a b m j p q d : ℕ}
  {f : Fin k → ℕ}

open Bounds1158.Matrix

theorem contain (x : Fin s ↪ V) (y : Fin t ↪ V)
    (e : ∀ i j, G.Adj (x i) (y j)) : completeBipartiteGraph (Fin s) (Fin t) ⊑ G := by
  let g : Fin s ⊕ Fin t → V := Sum.elim x y
  have inj : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (x.injective h)
    · exact ((e i j).ne h).elim
    · exact ((e j i).ne h.symm).elim
    exact congrArg Sum.inr (y.injective h)
  have hom : ∀ ⦃i j⦄, (completeBipartiteGraph (Fin s) (Fin t)).Adj i j →
      G.Adj (g i) (g j) := by
    rintro (i|i) (j|j) h
    · simp [completeBipartiteGraph] at h
    · exact e i j
    · exact (e j i).symm
    simp [completeBipartiteGraph] at h
  exact ⟨⟨⟨g,fun u => hom u⟩,inj⟩⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem no_matrix (h : ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ G) :
    Bounds1158.Matrix.Free (fun x => G.neighborFinset x) univ univ t s := by
  intro D _ b
  by_contra! g
  let A := univ.filter (fun x => D ⊆ G.neighborFinset x)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card D by simp [b])
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card A by
      rw [Fintype.card_fin,Fintype.card_coe];exact g)
  apply h
  apply contain (u.trans (Function.Embedding.subtype (· ∈ D)))
    (v.trans (Function.Embedding.subtype (· ∈ A)))
  intro i j
  exact ((G.mem_neighborFinset _ _).mp ((mem_filter.mp (v j).property).2 (u i).property)).symm

theorem stars (h : ¬ completeBipartiteGraph (Fin s) (Fin (t+1)) ⊑ G) :
    ∑ x, (G.degree x).descFactorial s ≤ (Fintype.card V).descFactorial s*t := by
  have z := Nat.mul_le_mul_left s.factorial (Bounds714.Second.choose_sum (no_matrix h))
  rw [Finset.mul_sum,← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose] at z
  simpa only [Nat.descFactorial_eq_factorial_mul_choose,row,univ_inter,
    SimpleGraph.card_neighborFinset_eq_degree,card_univ] using z

#print axioms contain
#print axioms no_matrix
#print axioms stars
end Bounds558.Moment
