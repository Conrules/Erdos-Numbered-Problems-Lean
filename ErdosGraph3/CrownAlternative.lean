import ErdosGraph3.CrownDeletion
import ErdosGraph3.FanPathRemoval
import ErdosGraph3.CutDefectRange

/-!
# A vertex-deletion alternative at the crown size

At 2(d+1) vertices and d(d+1) edges either a minimizing
pattern has a vertex of degree at most d−1, or it is a
crown. In the first case the minimum is bounded below
by the minimum for 2d+1 vertices and d²+1 edges. In the
second case there is a strict increase from d(d+1)−1.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {n k l a d : ℕ} {H J K : SimpleGraph (Fin k)} {A : Finset (Fin k)}
  {x y z u v w i j : Fin k}

theorem alternative (p : 0 < d) (s : k+1 = 2*(d+1)) (lq : l+1 = (d+1)*d)
    (hn : sufficientOrder (k+1) ≤ n) :
    minExtremalNumber n k (d^2+1) ≤ minExtremalNumber n (k+1) (l+1) ∨
    minExtremalNumber n (k+1) l < minExtremalNumber n (k+1) (l+1) := by
  have u : l+1 ≤ (k+1)^2/4 := by
    rw [s,lq]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
    nlinarith
  have v : l+1 ≤ (k+1).choose 2 := by
    rw [Nat.choose_two_right,add_tsub_cancel_right]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    rw [lq,show k = 2*d+1 by omega]
    nlinarith
  obtain ⟨H,e,f⟩ := minimum n v
  by_cases b : ∀ x, d ≤ D H x
  · right
    obtain ⟨A,h⟩ := Cut.optimal_cut (by omega) hn u f.le
    have c := assemble p s (e.trans lq) h b
    have r : 0 < l := by nlinarith
    have kn : k+1 ≤ n := by
      have := (max_le_iff.mp hn).1
      omega
    exact (c.step kn e r).trans_eq f
  push Not at b
  obtain ⟨x,r⟩ := b
  left
  rw [← f]
  exact Fan.delete_vertex n H x (by rw [e,lq]; nlinarith)

theorem strict (p : 0 < d) (s : k+1 = 2*(d+1)) (lq : l+1 = (d+1)*d)
    (hn : sufficientOrder (k+1) ≤ n)
    (gap : minExtremalNumber n (k+1) l < minExtremalNumber n k (d^2+1)) :
    minExtremalNumber n (k+1) l < minExtremalNumber n (k+1) (l+1) :=
  (alternative p s lq hn).elim (fun e => gap.trans_le e) id

#print axioms alternative
#print axioms strict
end Bounds766.Crown
