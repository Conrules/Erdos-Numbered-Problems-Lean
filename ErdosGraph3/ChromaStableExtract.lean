import ErdosGraph3.ChromaStableBase

/-!
# Removing several independent sets at a controlled cost

Either at most q(r+1) exceptional vertices suffice to
bring the independence number down to r, or deleting
exactly q(r+1) vertices costs at most q colours. We keep
a critical subset in the second case.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

lemma monotone (u : Paint G T p) (a : S ⊆ T) (b : p ≤ k) : Paint G S k := by
  obtain ⟨f,i,g⟩ := u
  exact ⟨f,fun _ j => (i _ (a j)).trans_le b,fun _ j _ w => g _ (a j) _ (a w)⟩

lemma critical_subset (u : ¬ Paint G S k) : ∃ T ⊆ S, Critical G T k := by
  let F := S.powerset.filter fun U => ¬ Paint G U k
  obtain ⟨T,i,l⟩ := F.exists_min_image card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,u⟩⟩
  obtain ⟨e,g⟩ := mem_filter.mp i
  have h := mem_powerset.mp e
  refine ⟨T,h,g,fun U u => ?_⟩
  by_contra! a
  exact (card_lt_card u).not_ge (l U (mem_filter.mpr
    ⟨mem_powerset.mpr (u.1.trans h),a⟩))

lemma extract (u : ¬ Paint G S k) (a : q ≤ k) (r : ℕ) :
    (∃ T ⊆ S, #S ≤ #T + (r+1)*q ∧ Limited Gᶜ T r) ∨
    (∃ T ⊆ S, #T + (r+1)*q ≤ #S ∧ Critical G T (k-q)) := by
  induction q generalizing S k with
  | zero =>
    obtain ⟨T,e,v⟩ := critical_subset u
    exact Or.inr ⟨T,e,by simpa using card_le_card e,by simpa⟩
  | succ q ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    by_cases g : Limited Gᶜ S r
    · exact Or.inl ⟨S,le_rfl,by omega,g⟩
    unfold Limited at g
    push Not at g
    obtain ⟨J,s,c,w⟩ := g
    obtain ⟨B,e,h⟩ := exists_subset_card_eq (show r+1 ≤ #J from w)
    have l : Gᶜ.IsClique (B : Set V) := fun _ i _ j => c (e i) (e j)
    have m : ¬ Paint G (S \ B) k := fun t => u (fresh t l)
    have t := card_sdiff_add_card_eq_card (e.trans s)
    rw [h] at t
    rcases ih m (by omega) with ⟨T,b,z,i⟩|⟨T,b,z,i⟩
    · refine Or.inl ⟨T,b.trans sdiff_subset,?_,i⟩
      rw [Nat.mul_succ]
      omega
    refine Or.inr ⟨T,b.trans sdiff_subset,?_,by simpa using i⟩
    rw [Nat.mul_succ]
    omega

#print axioms monotone
#print axioms critical_subset
#print axioms extract
end Bounds87.Stable
