import ErdosGraph3.ChromaStableCover

/-!
# Extracting a clique at near equality

If the independence number is at most r+1, every
independent r-set leaves a clique outside all its
closed neighbourhoods. The size estimate makes this
clique large when the initial set is near the upper bound.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

lemma spare (u : Limited Gᶜ S (r+1)) (e : T ⊆ S)
    (v : Gᶜ.IsClique (T : Set V)) (h : #T = r) :
    G.IsClique (↑(S \ cover G S T) : Set V) := by
  intro x i y j d
  obtain ⟨a,p⟩ := mem_sdiff.mp i
  obtain ⟨b,q⟩ := mem_sdiff.mp j
  by_contra! l
  have t : y ∉ cover G S (insert x T) := by
    rw [cover,biUnion_insert]
    exact fun g => (mem_union.mp g).elim (fun w =>
      (mem_ball.mp w).2.elim d.symm l) q
  have w := u (insert_subset b (insert_subset a e))
    (extend b t (extend a p v))
  have f : y ∉ insert x T := fun z => t (self G (insert_subset a e) z)
  rw [card_insert_of_notMem f,card_insert_of_notMem (fun z => p (self G e z)),h] at w
  omega

lemma Low.clique (l : Low G S D) (u : Limited Gᶜ S (r+1))
    (p : (r+1)*D ≤ #S+b) (a : b < D) :
    ∃ X ⊆ S, G.IsClique (X : Set V) ∧ D ≤ #X+b := by
  obtain ⟨J,e,f,q⟩ := Bounds627.maximal G S
  have t : #S ≤ #J*D := by
    have m := l.remaining q (empty_subset _) (by simp)
    simpa [cover] using m
  have c : r ≤ #J := by
    by_contra! i
    have := Nat.mul_le_mul_right D i.le
    rw [add_mul,one_mul] at p
    omega
  obtain ⟨T,j,g⟩ := exists_subset_card_eq c
  have h : T ⊆ S := j.trans e
  have w : Gᶜ.IsClique (T : Set V) := fun _ x _ y => f (j x) (j y)
  refine ⟨_,sdiff_subset,spare u h w g,?_⟩
  have i := l.cover_le h
  rw [g] at i
  rw [add_mul,one_mul] at p
  have : #S ≤ #(S \ cover G S T) + #(cover G S T) := card_le_card_sdiff_add_card
  omega

#print axioms spare
#print axioms Low.clique
end Bounds87.Stable
