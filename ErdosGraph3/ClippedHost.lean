import ErdosGraph3.ClippedMargin
import ErdosGraph3.BridgePrune

/-!
# The entropy board in a graph excluding H₅

Retain vertices of load at most four times the order. The adjacent
codegrees on the retained set are at most four times the square root
of the ambient order. No condition is imposed on other pairs.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {N D d : ℕ} {r : ℝ}

lemma first_set (eq : Fintype.card V = N) (pos : 0 < N) (no : ¬H5 ⊑ G) :
    ∃ S : Finset V, N ≤ 2 * #S ∧ (∀ y ∈ S, load G y ≤ 4*N) ∧
      ∃ x ∈ S, ∀ y ∈ S, deg G S y ≤ deg G S x := by
  let S := univ.filter (fun x => load G x ≤ 4*N)
  have sz : N ≤ 2 * #S := by
    have q := total_load no
    rw [eq] at q
    have h := prune univ (load G) (4*N) (by rw [card_univ,eq]; nlinarith)
    rwa [card_univ,eq] at h
  obtain ⟨x,hx,hi⟩ := exists_max_image S (deg G S) (card_pos.mp (by omega))
  exact ⟨S,sz,fun _ hy => (mem_filter.mp hy).2,x,hx,hi⟩

lemma Scale.board (s : Scale N r d) (pos : 0 < N)
    (half : N ≤ 2 * #S) (dp : 0 < D)
    (loads : ∀ y ∈ S, load G y ≤ 4*N) (red : ∀ y ∈ S, deg G S y ≤ D) :
    Board G S #S D (4*r^64) := by
  have rp := s.rp
  apply board_of_edge rfl (by exact_mod_cast (show 0 < #S by omega))
    (by exact_mod_cast dp) (by positivity) (fun y hy => Nat.cast_le.mpr (red y hy))
  intro z hz i hi
  have a := narrow_adjacent pos (show load G z ≤ 8*N by linarith [loads z hz])
    (U := near G S z) (fun _ hy => (mem_near.mp hy).2) hi
  have e : (deg G (near G S z) i:ℝ)^2 ≤ 12*N := by exact_mod_cast a
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  linarith only [e,s.size,s.xp]

theorem Scale.thin [DecidableRel H.Adj] (s : Scale N r d)
    (eq : Fintype.card V = N) (pos : 0 < N) (edges : 36*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d) (half : N ≤ 2 * #S) (dp : 0 < D)
    (loads : ∀ y ∈ S, load G y ≤ 4*N) (red : ∀ y ∈ S, deg G S y ≤ D)
    (thin : 2048*(d:ℝ)*D ≤ (N:ℝ)*log r) :
    Fits H G (core H N D) S := by
  have sz : (#(core H N D):ℝ) ≤ D := by
    exact_mod_cast (show #(core H N D) ≤ D by have := core_size H pos edges D; omega)
  have m := s.margin (n := #S) (by exact_mod_cast half)
    (by exact_mod_cast (card_le_univ S).trans_eq eq) (by exact_mod_cast dp) thin sz
  exact pack_clipped (s.board pos half dp loads red) m (low.restrict (subset_univ _)) le_rfl

#print axioms first_set
#print axioms Scale.board
#print axioms Scale.thin
end Bounds567.Packing.Clipped
