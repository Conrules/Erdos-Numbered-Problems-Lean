import ErdosGraph3.ConfigLinkBlock

/-!
# Enough unused subedges inside the block

When any outside edge remains, maximality implies two facts.
It cannot use u vertices of the block. Also the block is within
u vertices of its volume budget. Thus its internal u-sets are
numerous enough to restore the full original edge count.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


lemma capacity (q : 2 ≤ u) (i : u+2 ≤ n) : n+u ≤ n.choose u + 1 := by
  induction n, i using Nat.le_induction with
  | base =>
    rw [Nat.choose_symm_add,Nat.choose_two_right,show u+2-1 = u+1 by omega]
    have : 4*u+2 ≤ (u+2)*(u+1) := by nlinarith
    omega
  | succ n p ih =>
    rw [Nat.choose_succ_left _ _ (by omega)]
    have := Nat.choose_pos (by omega : u-1 ≤ n)
    omega

lemma Block.separate (b : Block H B d s) (w : Uniform H (d+u))
    (p : e ∈ H \ B) :
    #(ground B ∩ e) < u ∧ d * #B < #(ground B) + u := by
  obtain ⟨m,z⟩ := mem_sdiff.mp p
  have h := b.small
  have i := card_insert_of_notMem z
  have t : d * #(insert e B) < #(ground (insert e B)) := by
    by_contra! a
    have v := b.maximal (insert_subset m b.sub) (by omega) a
    omega
  rw [ground_insert,i,Nat.mul_succ] at t
  have j := card_union_add_card_inter (ground B) e
  rw [w m] at j
  have := b.bound
  omega

lemma Block.space (b : Block H B d s) (w : Uniform H (d+u)) (p : 0 < d)
    (q : 2 ≤ u) (i : (H \ B).Nonempty) : #B ≤ (#(ground B)).choose u := by
  by_cases h : B.Nonempty
  · obtain ⟨e,z⟩ := h
    have t := card_le_card (member z)
    rw [w (b.sub z)] at t
    obtain ⟨g,a⟩ := i
    have j := (Nat.le_mul_of_pos_left #B p).trans_lt (b.separate w a).2
    by_cases k : u+2 ≤ #(ground B)
    · have := capacity q k
      omega
    have y : #(ground B) = d+u := by omega
    have g : B ⊆ {ground B} := by
      intro f m
      exact mem_singleton.mpr (eq_of_subset_of_card_le (member m)
        (by rw [w (b.sub m),y]))
    have l := card_le_card g
    rw [card_singleton] at l
    exact l.trans (Nat.choose_pos (by omega))
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

#print axioms capacity
#print axioms Block.separate
#print axioms Block.space
end Bounds1157.Links
