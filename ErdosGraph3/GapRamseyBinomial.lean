import ErdosGraph3.GapRamseyBase

/-!
# The binomial bound on two-colourings

Split at one vertex, removing that vertex from both
parts. In the first part a red clique can be extended by
one, and in the second this holds for blue cliques.
-/

noncomputable section
namespace RamseyGaps
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma Limited.empty (g : Limited G S 0) : S = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ i => (Nat.lt_irrefl _) (g.pos i)

lemma partition (g : Avoid G S (m+1) (n+1)) (i : x ∈ S) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ #A+#B+1 = #S ∧
      Avoid G A m (n+1) ∧ Avoid G B (m+1) n := by
  let A := (S.erase x).filter (G.Adj x)
  let B := (S.erase x).filter (fun y => ¬ G.Adj x y)
  have a : A ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have b : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have e : #A+#B = #(S.erase x) := card_filter_add_card_filter_not _
  refine ⟨A,B,a,b,?_,⟨g.1.drop a i (fun _ j => (mem_filter.mp j).2),
    g.2.restrict a⟩,g.1.restrict b,g.2.drop b i ?_⟩
  · rw [e,card_erase_add_one i]
  intro y j
  obtain ⟨v,t⟩ := mem_filter.mp j
  exact ⟨(mem_erase.mp v).1.symm,t⟩

theorem Avoid.binomial (g : Avoid G S m n) : #S < (m+n).choose m := by
  induction m generalizing n S with
  | zero => simp [g.1.empty]
  | succ m ih =>
    induction n generalizing S with
    | zero => simp [g.2.empty]
    | succ n jh =>
      rcases S.eq_empty_or_nonempty with e|⟨x,i⟩
      · rw [e,card_empty]
        exact Nat.choose_pos (by omega)
      obtain ⟨A,B,_,_,e,f,t⟩ := partition g i
      have l := ih f
      have r := jh t
      rw [show m+1+(n+1) = m+1+n+1 by omega,Nat.choose_succ_succ,
        show m+1+n = m+(n+1) by omega]
      rw [show m+1+n = m+(n+1) by omega] at r
      change #B < (m+(n+1)).choose (m+1) at r
      rw [← e]
      change #A+#B+1+1 ≤ (m+(n+1)).choose m + (m+(n+1)).choose (m+1)
      rw [show #A+#B+1+1 = #A+1+(#B+1) by omega]
      exact Nat.add_le_add l r
#print axioms partition
#print axioms Avoid.binomial
end RamseyGaps
