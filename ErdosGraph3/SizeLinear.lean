import ErdosGraph3.SizeCore
import ErdosGraph3.SizePrune

/-!
# Erdős 567(iii) for targets of degeneracy up to order m^(2/5)

For a target H with m edges and no isolates, it suffices that N ≥ 36 m
and N² ≥ 2916 d⁵, where d is its degeneracy. Thus every fixed K gives a
linear bound on R(H₅,H) throughout d⁵ ≤ K m². This is a partial result.
The proof combines ordered book counts with a two-stage greedy embedding.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
  {N d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]

theorem h5_embed (eq : Fintype.card V = N) (pos : 0 < N)
    (edges : 36 * #H.edgeFinset ≤ N) (order : 6 * Fintype.card W ≤ N)
    (hd : Degenerate H univ d) (limit : 2916 * d^5 ≤ N^2)
    (no : ¬ H5 ⊑ G) : H ⊑ Gᶜ := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ pos)
  obtain ⟨S,hS,x,_,lx,high⟩ := first_prune eq pos no
  let D := deg G S x
  by_cases low : 3 * d * D ≤ N
  · have room : #(@univ W _) + d * D ≤ #S := by rw [card_univ]; nlinarith
    exact (greedy hd high room).copy
  have red : N < 3 * d * D := lt_of_not_ge low
  have dp : 0 < D := Nat.pos_of_ne_zero fun e => by simp [e] at red
  obtain ⟨B,sub,sz,L,loc,good⟩ := second_prune eq lx (near G S x)
    (fun _ hy => (mem_near.mp hy).2) (show #(near G S x) = D from rfl) dp
  have spare := compare_degrees limit red loc
  have small := core_size H pos edges D
  have room : #(core H N D) + d * L ≤ #B := by nlinarith
  have emb := greedy (hd.restrict (subset_univ _)) good room
  exact core_extend hS order high (emb.mono (sub.trans near_subset))

theorem erdos_567_h5 (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 36 * #H.edgeFinset ≤ N) (hd : Degenerate H univ d)
    (limit : 2916 * d^5 ≤ N^2) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  have sz := size_no_isolates H active
  exact h5_embed eq pos edges (by omega) hd limit

theorem erdos_567_h5_linear (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (pos : 0 < Fintype.card V) (active : ∀ x, ∃ y, H.Adj x y)
    (hd : Degenerate H univ d) {K : ℕ} (hk : 0 < K)
    (scale : d^5 ≤ K^2 * (#H.edgeFinset)^2)
    (size : 54 * K * #H.edgeFinset ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have cf : 36 ≤ 54 * K := by omega
  apply erdos_567_h5 G H rfl pos active ((Nat.mul_le_mul_right _ cf).trans size) hd
  calc
    _ ≤ 2916 * (K^2 * (#H.edgeFinset)^2) := Nat.mul_le_mul_left _ scale
    _ = (54 * K * #H.edgeFinset)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left size _

#print axioms h5_embed
#print axioms erdos_567_h5
#print axioms erdos_567_h5_linear
end Bounds567
