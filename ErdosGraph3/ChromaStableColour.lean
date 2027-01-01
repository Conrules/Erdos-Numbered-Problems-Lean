import ErdosGraph3.ChromaStablePaint

/-!
# Colouring a set near equality with a bounded palette

When α ≤ r and the closed degrees are at most D,
the trivial upper bound for the order is rD. If the
order is within b of this bound and (r+1)b < D, it
suffices to use the larger of the clique number and rb.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

theorem colour (l : Low G S D) (u : Limited Gᶜ S r)
    (q : r*D ≤ #S+b) (h : (r+1)*b < D) (a : r*b ≤ p)
    (j : Limited G S p) : Paint G S p := by
  induction r generalizing S with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ i => (u.pos i).false
    subst S
    exact ⟨fun _ => 0,by simp,by simp⟩
  | succ r ih =>
    have z : (r+1)*b+b < D := by rwa [Nat.succ_mul] at h
    have w : b < D := by omega
    obtain ⟨X,e,c,g⟩ := Bounds627.maximal Gᶜ S
    rw [compl_compl] at c g
    obtain ⟨Y,i,v,t⟩ := l.clique u q w
    have y := g i v
    have f : D ≤ #X+b := by omega
    have m : #X ≤ D := by
      have d : 0 < #X := by omega
      obtain ⟨x,s⟩ := card_pos.mp d
      exact (card_le_card (incl c e s)).trans (l x (e s))
    have cut := l.cross u q c e g
    have o := strip cut e u (by omega)
    refine add_block (l.out c e f) cut o (j e c) a ?_
    refine ih (l.sub sdiff_subset) o ?_ ?_ ?_ (j.restrict sdiff_subset)
    · have := card_sdiff_add_card_eq_card e
      rw [Nat.succ_mul] at q
      omega
    · omega
    rw [Nat.succ_mul] at a
    omega

#print axioms colour
end Bounds87.Stable
