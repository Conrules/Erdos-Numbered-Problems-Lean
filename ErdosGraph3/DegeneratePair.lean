import ErdosGraph3.DegenerateExtend

/-!
# Finding a sparse pair when embedding fails

Run the greedy argument in a degeneracy order. If it
fails, there are two large sets with a uniform bound on
red degrees from the first set into the second. The sets
need not be disjoint.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}

theorem embed (h : Stable C S r z) (p : 0 < z) (q : 0 < r)
    (g : Degenerate G A d) (s : (#A+1)*z*r^d ≤ #S) (u : D ⊆ A) :
    ∃ f, Good G A D C S r z d f := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with w|l
    · subst D
      have a : 0 < #S := lt_of_lt_of_le (by positivity) s
      obtain ⟨v,_⟩ := card_pos.mp a
      refine ⟨fun _ => v,⟨by simp,by simp [Set.InjOn],by simp⟩,?_⟩
      intro x _ _ _
      simpa [pool,quota,deg,Bounds567.near] using s
    obtain ⟨x,i,f⟩ := g D u l
    have j := (erase_subset x D).trans u
    obtain ⟨e,b⟩ := ih _ (erase_ssubset i) j
    have w := b.next h p q j (u i) (notMem_erase _ _)
      ((deg_mono G (erase_subset x D) x).trans f)
    rwa [insert_erase i] at w

theorem pair (g : Degenerate G A d) (p : 0 < z) (q : 0 < r)
    (s : (#A+1)*z*r^d ≤ #S) (v : ¬Lands G A C S) :
    ∃ T ⊆ S, z ≤ #T ∧ ∃ U ⊆ S, z ≤ #U ∧ ∀ x ∈ T, r * deg C U x < #U := by
  have h : ¬Stable C S r z := by
    intro h
    obtain ⟨e,b⟩ := embed h p q g s Subset.rfl
    exact v ⟨e,b.toPlaces⟩
  unfold Stable at h
  push Not at h
  obtain ⟨B,t,m,u⟩ := h
  exact ⟨_,filter_subset _ _,u,B,t,m,fun _ i => (mem_filter.mp i).2⟩

#print axioms embed
#print axioms pair
end Bounds545.Sparse
